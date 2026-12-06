"""Read-only Geode collection via gfsh, Jolokia and deterministic simulation."""

import json
import math
import re
import subprocess
from collections.abc import Callable, Mapping
from dataclasses import dataclass, replace
from enum import Enum
from typing import Protocol
from urllib.error import HTTPError
from urllib.parse import urlsplit
from urllib.request import Request, urlopen

from .models import (
    ACCESSOR,
    AGGREGATE_ONLY,
    MemberCollection,
    MemberObservation,
    RegionType,
    is_count,
)
from .registry import RegionRegistration, valid_identifier, valid_region_path


class ReadOnlyOp(Enum):
    LIST_MEMBERS = "list members"
    DESCRIBE_REGION = "describe region"
    SHOW_REGION_METRICS = "show metrics"
    LIST_GATEWAYS = "list gateways"
    LIST_DISK_STORES = "list disk-stores"


class ReadError(Exception):
    """A read failed or did not produce attributable evidence."""


class MissingBean(ReadError):
    """Jolokia explicitly reported InstanceNotFoundException."""


class DiagnosticsAdapter(Protocol):
    def collect_region(self, path: str, region: RegionRegistration) -> MemberCollection: ...
    def member_health(self) -> dict: ...
    def gateway_sender_backlog(self) -> dict: ...
    def disk_store_status(self) -> dict: ...


@dataclass(frozen=True)
class CommandOutput:
    returncode: int
    stdout: str
    stderr: str = ""


Runner = Callable[[str, float], CommandOutput]

METRIC_NAMES = {
    "configuredRedundancy": "configured_redundancy",
    "actualRedundancy": "actual_redundancy",
    "numBucketsWithoutRedundancy": "num_buckets_without_redundancy",
    "bucketCount": "bucket_count",
}
PARTITION_POLICIES = {"PARTITION", "PERSISTENT_PARTITION"}
REPLICATE_POLICIES = {"REPLICATE", "PERSISTENT_REPLICATE"}


def _region_type(policy: str) -> RegionType | None:
    normalized = re.sub(r"[ -]+", "_", policy.upper())
    if normalized in PARTITION_POLICIES:
        return RegionType.PARTITION
    if normalized in REPLICATE_POLICIES:
        return RegionType.REPLICATE
    return None


def _timeout(value: float) -> float:
    if not math.isfinite(value) or value <= 0:
        raise ValueError("Read timeout must be positive and finite")
    return value


def _attributed_absence(member: str, kind: RegionType) -> MemberObservation:
    if kind == RegionType.REPLICATE:
        return MemberObservation(member, kind, replica_present=False)
    return MemberObservation(member, kind, region_missing_on_host=True)


def _available(items: list[dict], field: str) -> dict:
    return {"state": "observed" if items else "not_configured", field: items}


def _gateway_backlog(senders: list[dict]) -> dict:
    result = _available(senders, "senders")
    if senders and any(not is_count(sender["queue_size"]) for sender in senders):
        result.update(state="unavailable", reason="queue_size_unmeasured")
    return result


def _read_unavailable(reason: str) -> dict:
    return {"state": "unavailable", "reason": reason}


def _cells(line: str) -> list[str]:
    return [cell.strip() for cell in line.split("|")]


def _table(text: str, columns: tuple[str, ...]) -> list[list[str]] | None:
    lines = text.splitlines()
    for index, line in enumerate(lines):
        if tuple(_cells(line)) != columns:
            continue
        if index + 1 == len(lines) or not re.fullmatch(r"[\s|+-]*-[\s|+-]*", lines[index + 1]):
            raise ReadError("unparseable_output")
        rows = []
        for row in lines[index + 2:]:
            if "|" not in row:
                break
            cells = _cells(row)
            if len(cells) != len(columns):
                raise ReadError("unparseable_output")
            rows.append(cells)
        return rows
    return None


def parse_list_members(text: str) -> dict[str, str]:
    count = re.search(r"^Member Count\s*:\s*(\d+)\s*$", text, re.MULTILINE)
    if count is None:
        if re.search(r"^No Members Found\.?$", text, re.IGNORECASE | re.MULTILINE):
            return {}
        raise ReadError("unparseable_membership_view")
    rows = _table(text, ("Name", "Id"))
    if int(count[1]) == 0 and not rows:
        return {}
    if rows is None or len(rows) != int(count[1]):
        raise ReadError("unparseable_membership_view")
    members = {}
    for name, member_id in rows:
        member_id = member_id.removesuffix(" [Coordinator]")
        name = name or member_id
        if name in members:
            raise ReadError("ambiguous_membership_view")
        members[name] = member_id
    if not all(members.values()) or len(set(members.values())) != len(members):
        raise ReadError("ambiguous_membership_view")
    return members


def parse_describe_region(text: str, path: str) -> tuple[dict[str, RegionType | None], set[str]]:
    hosts = {}
    accessors = set()
    found = False
    for block in re.split(r"(?m)(?=^Name\s*:)", text):
        name = re.search(r"^Name\s*:\s*(\S+)\s*$", block, re.MULTILINE)
        policy = re.search(r"^Data Policy[ \t]*:[ \t]*([^\r\n]+)", block, re.MULTILINE)
        if not name or not policy or "/" + name[1].lstrip("/") != path:
            continue
        for roster in re.finditer(
            r"^(Hosting|Accessor) Members[ \t]*:[ \t]*(\S[^\n]*)(\n(?:[ \t]+[\w.,-]+[ \t]*(?=\n|$)))*",
            block,
            re.MULTILINE,
        ):
            names = re.split(r"[,\s]+", block[roster.start(2):roster.end()].strip())
            if not all(valid_identifier(member) for member in names):
                raise ReadError("unparseable_region_description")
            found = True
            if roster[1] == "Accessor" or policy[1].strip().upper() == "EMPTY" or re.search(
                r"\|\s*local-max-memory\s*\|\s*0\s*$", block, re.MULTILINE
            ):
                accessors.update(names)
                continue
            for member in names:
                if member in hosts:
                    raise ReadError("ambiguous_region_description")
                hosts[member] = _region_type(policy[1].strip())
    if not found:
        raise ReadError("unparseable_region_description")
    return {member: kind for member, kind in hosts.items() if member not in accessors}, accessors


def parse_region_metrics(text: str, path: str, member: str, kind: RegionType) -> MemberObservation:
    if re.search(r"^Cluster-wide Region Metrics\s*$", text, re.MULTILINE):
        return MemberObservation(member, reason=AGGREGATE_ONLY)
    header = re.search(r"^Metrics for region:(\S+) On Member (.+?)\s*$", text, re.MULTILINE)
    if not header or (header[1], header[2]) != (path, member):
        return MemberObservation(member, reason="unattributed_member_metrics")
    if kind == RegionType.REPLICATE:
        # A member-attributed row affirms presence. The -1 partition metrics carry no meaning here.
        if not re.search(r"^region[ \t]*\|[^\n|]+\|[ \t]*\S", text, re.MULTILINE):
            return MemberObservation(member, reason="missing_replicate_metrics")
        return MemberObservation(member, kind, replica_present=True)
    values = {}
    for row in text.splitlines():
        cells = _cells(row)
        if len(cells) != 3 or cells[1] not in METRIC_NAMES:
            continue
        key = METRIC_NAMES[cells[1]]
        if key in values or not re.fullmatch(r"[0-9]+", cells[2]):
            return MemberObservation(member, reason="invalid_partition_metrics")
        values[key] = int(cells[2])
    if len(values) != len(METRIC_NAMES):
        return MemberObservation(member, reason="missing_required_partition_fields")
    return MemberObservation(member, kind, **values)


class GfshReadOnlyAdapter:
    def __init__(
        self,
        *,
        runner: Runner | None = None,
        gfsh: str = "gfsh",
        locator: str | None = None,
        timeout: float = 10,
    ):
        if locator is not None and not re.fullmatch(r"[A-Za-z0-9_.:-]+\[[0-9]{1,5}\]", locator):
            raise ValueError("Expected a locator in host[port] form")
        self._timeout = _timeout(timeout)
        self._gfsh = gfsh
        self._locator = locator
        self._runner = runner if runner is not None else self._subprocess

    def _subprocess(self, command: str, timeout: float) -> CommandOutput:
        args = [self._gfsh]
        if self._locator is not None:
            args.extend(("-e", f"connect --locator={self._locator}"))
        args.extend(("-e", command))
        result = subprocess.run(
            args, stdin=subprocess.DEVNULL, capture_output=True,
            text=True, encoding="utf-8", errors="replace", timeout=timeout, check=False,
        )
        return CommandOutput(result.returncode, result.stdout, result.stderr)

    def _execute(self, op: ReadOnlyOp, *, path: str | None = None, member: str | None = None) -> CommandOutput:
        if not isinstance(op, ReadOnlyOp):
            raise TypeError("Operation is outside the gfsh read-only allowlist")
        if op == ReadOnlyOp.DESCRIBE_REGION and valid_region_path(path) and member is None:
            command = f"{op.value} --name={path}"
        elif op == ReadOnlyOp.SHOW_REGION_METRICS and valid_region_path(path) and valid_identifier(member):
            command = f"{op.value} --region={path} --member={member}"
        elif op in {ReadOnlyOp.LIST_MEMBERS, ReadOnlyOp.LIST_GATEWAYS, ReadOnlyOp.LIST_DISK_STORES} and (
            path is None and member is None
        ):
            command = op.value
        else:
            raise ValueError("Invalid arguments for gfsh read-only operation")
        try:
            return self._runner(command, self._timeout)
        except (TimeoutError, subprocess.TimeoutExpired) as exc:
            raise ReadError("timeout") from exc
        except OSError as exc:
            raise ReadError("command_error") from exc

    def run(self, op: ReadOnlyOp, *, path: str | None = None, member: str | None = None) -> str:
        result = self._execute(op, path=path, member=member)
        if result.returncode != 0:
            raise ReadError("command_error")
        return result.stdout

    def _members(self) -> dict[str, str]:
        return parse_list_members(self.run(ReadOnlyOp.LIST_MEMBERS))

    def _sample(
        self, path: str, member: str, region_type: RegionType, *, hosting: bool
    ) -> MemberObservation:
        try:
            result = self._execute(ReadOnlyOp.SHOW_REGION_METRICS, path=path, member=member)
        except ReadError as exc:
            return MemberObservation(member, reason=str(exc))
        if not hosting:
            absent = re.compile(
                rf"^Unable to retrieve metrics[ \t]*:[ \t]*Region MBean for {re.escape(path)} "
                rf"on member {re.escape(member)} not found[ \t]*$",
                re.MULTILINE,
            )
            if absent.search(result.stdout):
                return _attributed_absence(member, region_type)
            return MemberObservation(member, reason="missing_host_region_attribution")
        if result.returncode != 0:
            return MemberObservation(member, reason="command_error")
        return parse_region_metrics(result.stdout, path, member, region_type)

    def _region_roles(self, path: str) -> tuple[dict[str, RegionType | None], set[str]]:
        result = self._execute(ReadOnlyOp.DESCRIBE_REGION, path=path)
        if re.search(rf"^Region[ \t]*:[ \t]*{re.escape(path)} not found[ \t]*$", result.stdout, re.MULTILINE):
            # Each online expected host still needs a separate, affirmative missing-bean result.
            return {}, set()
        if result.returncode != 0:
            raise ReadError("command_error")
        return parse_describe_region(result.stdout, path)

    def collect_region(self, path: str, region: RegionRegistration) -> MemberCollection:
        try:
            start = self._members()
        except ReadError:
            return MemberCollection(None, None)
        observations = []
        try:
            hosts, accessors = self._region_roles(path)
        except ReadError as exc:
            observations.extend(
                MemberObservation(member, reason=str(exc)) for member in region.expected_hosting_members
            )
        else:
            known_accessors = set(region.expected_accessor_members)
            observations.extend(
                MemberObservation(member, reason=ACCESSOR) for member in sorted(accessors | (hosts.keys() & known_accessors))
            )
            for member in sorted((hosts.keys() | set(region.expected_hosting_members)) - accessors - known_accessors):
                if member not in start:
                    observations.append(MemberObservation(member, reason="member_not_in_start_view"))
                elif member in hosts and hosts[member] != region.region_type:
                    observations.append(MemberObservation(member, reason="region_type_mismatch"))
                else:
                    observations.append(self._sample(path, member, region.region_type, hosting=member in hosts))

        try:
            end = tuple(sorted(self._members().values()))
        except ReadError:
            end = None
        return MemberCollection(tuple(sorted(start.values())), end, tuple(observations))

    def member_health(self) -> dict:
        try:
            members = self._members()
        except ReadError as exc:
            return _read_unavailable(str(exc))
        return {"state": "observed", "members": [
            {"member": member, "member_id": member_id, "status": "online"}
            for member, member_id in sorted(members.items())
        ]}

    def gateway_sender_backlog(self) -> dict:
        try:
            output = self.run(ReadOnlyOp.LIST_GATEWAYS)
            if re.search(r"^GatewaySenders or GatewayReceivers are not available in cluster\.?\s*$", output, re.MULTILINE):
                return _gateway_backlog([])
            for line in output.splitlines():
                columns = tuple(_cells(line))
                if not columns or columns[0] not in {"GatewaySender Id", "Sender Id"} or "Member" not in columns:
                    continue
                rows = _table(output, columns)
                queue_column = next((key for key in ("Queued Events", "Event Queue Size") if key in columns), None)
                senders = []
                for row in rows:
                    values = dict(zip(columns, row, strict=True))
                    if not row[0] or not values["Member"]:
                        raise ReadError("unparseable_gateway_inventory")
                    queue = values.get(queue_column, "")
                    senders.append({
                        "sender_id": row[0], "member": values["Member"],
                        "queue_size": int(queue) if re.fullmatch(r"[0-9]+", queue) else None,
                    })
                return _gateway_backlog(sorted(senders, key=lambda row: (row["sender_id"], row["member"])))
            # A receiver table alone is a successful sender/receiver inventory.
            if re.search(r"^GatewayReceiver(?:s| and Connected Senders)?\s*$", output, re.MULTILINE) and re.search(
                r"^\s*Member\s*\|\s*Port\s*\|", output, re.MULTILINE
            ):
                return _gateway_backlog([])
            raise ReadError("unparseable_gateway_inventory")
        except ReadError as exc:
            return _read_unavailable(str(exc))

    def disk_store_status(self) -> dict:
        try:
            output = self.run(ReadOnlyOp.LIST_DISK_STORES)
            if re.search(r"^No Disk Stores Found\.?\s*$", output, re.IGNORECASE | re.MULTILINE):
                return _available([], "disk_stores")
            rows = _table(output, ("Member Name", "Member Id", "Disk Store Name", "Disk Store ID"))
            if rows is None or any(not all(row) for row in rows):
                raise ReadError("unparseable_disk_store_inventory")
        except ReadError as exc:
            return _read_unavailable(str(exc))
        return _available([
            {"member": name, "member_id": member_id, "disk_store": store, "disk_store_id": store_id}
            for name, member_id, store, store_id in sorted(rows)
        ], "disk_stores")


JolokiaTransport = Callable[[dict, float], Mapping]
REGION_ATTRIBUTES = {
    metric[0].upper() + metric[1:]: field for metric, field in METRIC_NAMES.items()
}


def _bean_properties(bean: str) -> dict:
    domain, _, properties = bean.partition(":")
    if domain != "GemFire" or not properties:
        raise ReadError("invalid_gemfire_object_name")
    pairs = [part.split("=", 1) for part in properties.split(",")]
    if any(len(pair) != 2 for pair in pairs):
        raise ReadError("invalid_gemfire_object_name")
    result = dict(pairs)
    if len(result) != len(pairs):
        raise ReadError("invalid_gemfire_object_name")
    return result


class JolokiaMBeanAdapter:
    def __init__(self, url: str, *, transport: JolokiaTransport | None = None, timeout: float = 10):
        parsed = urlsplit(url)
        if parsed.scheme not in {"http", "https"} or not parsed.hostname or parsed.fragment or parsed.query:
            raise ValueError("Expected an HTTP(S) Jolokia endpoint")
        self._url = url
        self._timeout = _timeout(timeout)
        self._transport = transport if transport is not None else self._http

    def _http(self, payload: dict, timeout: float) -> Mapping:
        request = Request(
            self._url, json.dumps(payload).encode("utf-8"),
            headers={"Content-Type": "application/json", "Accept": "application/json"},
            method="POST",
        )
        try:
            with urlopen(request, timeout=timeout) as response:
                return json.load(response)
        except HTTPError as exc:
            with exc:
                if exc.code == 404:
                    try:
                        body = json.load(exc)
                        if isinstance(body, dict) and body.get("error_type") == "javax.management.InstanceNotFoundException":
                            raise MissingBean("member_region_bean_not_found") from exc
                    except (ValueError, UnicodeError):
                        pass
                raise ReadError(f"http_{exc.code}") from exc

    def _request(self, payload: dict):
        try:
            response = self._transport(payload, self._timeout)
        except TimeoutError as exc:
            raise ReadError("timeout") from exc
        except OSError as exc:
            if isinstance(getattr(exc, "reason", None), TimeoutError):
                raise ReadError("timeout") from exc
            raise ReadError("http_error") from exc
        except (ValueError, UnicodeError) as exc:
            raise ReadError("unparseable_jolokia_response") from exc

        if not isinstance(response, Mapping):
            raise ReadError("unparseable_jolokia_response")
        status = response.get("status")
        if status == 404 and response.get("error_type") == "javax.management.InstanceNotFoundException":
            raise MissingBean("member_region_bean_not_found")
        if status != 200:
            raise ReadError("jolokia_read_failed")
        return response

    def _search(self, pattern: str) -> list[str]:
        values = self._request({"type": "search", "mbean": pattern}).get("value")
        if not isinstance(values, list) or not all(isinstance(value, str) for value in values):
            raise ReadError("unparseable_jolokia_inventory")
        return sorted(set(values))

    def _read(self, bean: str, attributes: tuple[str, ...]) -> Mapping:
        response = self._request({"type": "read", "mbean": bean, "attribute": list(attributes)})
        request = response.get("request")
        if isinstance(request, Mapping) and isinstance(request.get("mbean"), str):
            properties = _bean_properties(request["mbean"])
            if properties != _bean_properties(bean):
                if properties.get("service") == "Region" and properties.get("type") == "Distributed":
                    raise ReadError(AGGREGATE_ONLY)
                raise ReadError("unattributed_jolokia_response")
        values = response.get("value")
        if len(attributes) == 1 and "value" in response and not isinstance(values, (list, Mapping)):
            return {attributes[0]: values}
        if not isinstance(values, Mapping) or values.keys() - set(attributes):
            raise ReadError("unparseable_jolokia_attributes")
        return values

    def _members(self) -> dict[str, str]:
        members = {}
        for bean in self._search("GemFire:type=Member,member=*"):
            properties = _bean_properties(bean)
            if set(properties) != {"type", "member"} or properties["type"] != "Member":
                raise ReadError("unparseable_jolokia_inventory")
            member = properties["member"]
            values = self._read(bean, ("Id", "Name"))
            member_id, name = values.get("Id"), values.get("Name")
            if (
                not isinstance(member_id, str) or not member_id or not isinstance(name, str)
                or (name and name != member) or member in members
            ):
                raise ReadError("unparseable_membership_view")
            members[member] = member_id
        if len(set(members.values())) != len(members):
            raise ReadError("ambiguous_membership_view")
        return members

    def _region_sample(self, bean: str, path: str, member: str, member_id: str, kind: RegionType) -> MemberObservation:
        attributes = ("RegionType", "FullPath", "Member")
        if kind == RegionType.PARTITION:
            attributes += ("LocalMaxMemory", *REGION_ATTRIBUTES)
        values = self._read(bean, attributes)
        if values.get("FullPath") != path or values.get("Member") not in (member, member_id):
            return MemberObservation(member, reason="unattributed_member_metrics")
        policy = values.get("RegionType")
        if not isinstance(policy, str):
            return MemberObservation(member, reason="missing_region_type")
        memory = values.get("LocalMaxMemory")
        if policy.upper() == "EMPTY" or (is_count(memory) and memory == 0):
            return MemberObservation(member, reason=ACCESSOR)
        if _region_type(policy) != kind:
            return MemberObservation(member, reason="region_type_mismatch")
        if kind == RegionType.REPLICATE:
            return MemberObservation(member, kind, replica_present=True)
        if not is_count(memory) or any(not is_count(values.get(key)) for key in REGION_ATTRIBUTES):
            return MemberObservation(member, reason="missing_required_partition_fields")
        return MemberObservation(member, kind, **{
            field: values[key] for key, field in REGION_ATTRIBUTES.items()
        })

    def _region_beans(self, object_path: str) -> dict[str, str]:
        beans = {}
        for bean in self._search(f"GemFire:service=Region,name={object_path},type=Member,member=*"):
            properties = _bean_properties(bean)
            member = properties.pop("member", None)
            if properties != {"service": "Region", "name": object_path, "type": "Member"} or not member:
                raise ReadError("unparseable_jolokia_inventory")
            if member in beans:
                raise ReadError("unparseable_jolokia_inventory")
            beans[member] = bean
        return beans

    def collect_region(self, path: str, region: RegionRegistration) -> MemberCollection:
        if not valid_region_path(path):
            raise ValueError("Invalid region path")
        # Geode quotes region paths containing a hyphen in the JMX ObjectName.
        object_path = f'"{path}"' if "-" in path else path
        kind = region.region_type
        expected = set(region.expected_hosting_members)
        expected_accessors = set(region.expected_accessor_members)
        try:
            start = self._members()
        except ReadError:
            return MemberCollection(None, None)

        observations = {}
        try:
            beans = self._region_beans(object_path)
        except ReadError as exc:
            observations = {member: MemberObservation(member, reason=str(exc)) for member in expected}
        else:
            for member in sorted(beans.keys() | expected):
                if member in expected_accessors:
                    observations[member] = MemberObservation(member, reason=ACCESSOR)
                    continue
                if member not in start or not valid_identifier(member):
                    observations[member] = MemberObservation(member, reason="member_not_in_start_view")
                    continue
                bean = f"GemFire:service=Region,name={object_path},type=Member,member={member}"
                try:
                    observations[member] = self._region_sample(bean, path, member, start[member], kind)
                except ReadError as exc:
                    observations[member] = MemberObservation(member, reason=str(exc))

            # An aggregate in the absence of per-member visibility cannot prove absence.
            attributed = bool(beans) or any(
                sample.reason is None or sample.reason == ACCESSOR for sample in observations.values()
            )
            absence_supported = attributed
            if not attributed:
                aggregate = f"GemFire:service=Region,name={object_path},type=Distributed"
                try:
                    count = self._read(aggregate, ("MemberCount",)).get("MemberCount")
                except MissingBean:
                    absence_supported = True
                except ReadError:
                    pass
                else:
                    if is_count(count):
                        for member in expected:
                            observations[member] = MemberObservation(member, reason=AGGREGATE_ONLY)
            if absence_supported:
                for member in expected:
                    sample = observations[member]
                    if sample.reason == "member_region_bean_not_found" and member not in beans:
                        observations[member] = _attributed_absence(member, kind)

        try:
            end = tuple(sorted(self._members().values()))
        except ReadError:
            end = None
        return MemberCollection(tuple(sorted(start.values())), end, tuple(observations.values()))

    def member_health(self) -> dict:
        try:
            members = self._members()
        except ReadError as exc:
            return _read_unavailable(str(exc))
        return {"state": "observed", "members": [
            {"member": member, "member_id": member_id, "status": "online"}
            for member, member_id in sorted(members.items())
        ]}

    def _member_beans(self, service: str, name_key: str) -> list[tuple[str, str, str]]:
        result = []
        for bean in self._search(f"GemFire:service={service},{name_key}=*,type=Member,member=*"):
            properties = _bean_properties(bean)
            member, name = properties.pop("member", None), properties.pop(name_key, None)
            if properties != {"service": service, "type": "Member"} or not member or not name:
                raise ReadError("unparseable_jolokia_inventory")
            result.append((name, member, bean))
        return sorted(result)

    def gateway_sender_backlog(self) -> dict:
        try:
            beans = self._member_beans("GatewaySender", "gatewaySender")
        except ReadError as exc:
            return _read_unavailable(str(exc))
        senders = []
        for sender, member, bean in beans:
            try:
                queue_size = self._read(bean, ("EventQueueSize",)).get("EventQueueSize")
            except ReadError:
                queue_size = None
            senders.append({
                "sender_id": sender, "member": member,
                "queue_size": queue_size if is_count(queue_size) else None,
            })
        return _gateway_backlog(senders)

    def disk_store_status(self) -> dict:
        try:
            beans = self._member_beans("DiskStore", "name")
        except ReadError as exc:
            return _read_unavailable(str(exc))
        stores = []
        for store, member, bean in beans:
            try:
                size = self._read(bean, ("TotalBytesOnDisk",)).get("TotalBytesOnDisk")
            except ReadError:
                size = None
            stores.append({
                "disk_store": store, "member": member,
                "total_bytes_on_disk": size if is_count(size) else None,
                "state": "observed" if is_count(size) else "unavailable",
            })
        return _available(stores, "disk_stores")


class FaultInjectingSimulatorAdapter:
    def __init__(
        self,
        *,
        collections: Mapping[str, MemberCollection] | None = None,
        faults: Mapping[str, str] | None = None,
        fail_start: bool = False,
        fail_end: bool = False,
        senders: tuple[dict, ...] = (),
        disk_stores: tuple[dict, ...] = (),
    ):
        self._collections = dict(collections or {})
        self._faults = dict(faults or {})
        self._fail_start = fail_start
        self._fail_end = fail_end
        self._senders = tuple(dict(sender) for sender in senders)
        self._disk_stores = tuple(dict(store) for store in disk_stores)

    def collect_region(self, path: str, region: RegionRegistration) -> MemberCollection:
        if self._fail_start or path not in self._collections:
            return MemberCollection(None, None)
        collection = self._collections[path]
        samples = tuple(
            replace(sample, reason=self._faults[sample.member_id])
            if sample.member_id in self._faults else sample
            for sample in collection.observations
        )
        return MemberCollection(collection.start_members, None if self._fail_end else collection.end_members, samples)

    def member_health(self) -> dict:
        if self._fail_start or any(sample.start_members is None for sample in self._collections.values()):
            return _read_unavailable("membership_view_unavailable")
        ids = {member for sample in self._collections.values() for member in sample.start_members}
        return {"state": "observed", "members": [
            {"member": member, "member_id": member, "status": "online"} for member in sorted(ids)
        ]}

    def gateway_sender_backlog(self) -> dict:
        return _gateway_backlog([dict(sender) for sender in self._senders])

    def disk_store_status(self) -> dict:
        return _available([dict(store) for store in self._disk_stores], "disk_stores")
