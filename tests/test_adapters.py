import io
import json
import re
from pathlib import Path
from urllib.error import HTTPError

import pytest

from geode_diagnostics_mcp.adapters import (
    CommandOutput,
    FaultInjectingSimulatorAdapter,
    GfshReadOnlyAdapter,
    JolokiaMBeanAdapter,
    ReadOnlyOp,
    parse_describe_region,
    parse_list_members,
    parse_region_metrics,
)
from geode_diagnostics_mcp.models import (
    AGGREGATE_ONLY,
    MemberCollection,
    MemberObservation,
    RegionType,
)
from geode_diagnostics_mcp.registry import RegionRegistration
from geode_diagnostics_mcp.verifier import verify_redundancy

FIXTURES = Path(__file__).parent / "fixtures"
PART, REP = RegionType.PARTITION, RegionType.REPLICATE


def capture(filename):
    text = (FIXTURES / filename).read_text(encoding="utf-8")
    blocks = re.split(r"(?m)^\(\d+\) Executing - (.+)\n", text)
    result = {}
    for command, output in zip(blocks[1::2], blocks[2::2], strict=True):
        result.setdefault(command, []).append(re.split(r"(?m)^=== ", output)[0].strip())
    return result


@pytest.fixture
def geode():
    return capture("geode_1_14_4_capture.txt")


@pytest.fixture
def accessor_geode():
    return capture("geode_1_14_4_accessor_capture.txt")


def capture_runner(outputs):
    def run(command, timeout):
        assert timeout > 0
        value = outputs[command]
        if isinstance(value, Exception):
            raise value
        return value if isinstance(value, CommandOutput) else CommandOutput(0, value)

    return run


def member_table(*names):
    lines = ["Member Count : " + str(len(names)), "Name | Id", "---- | ----"]
    lines.extend(f"{name} | member-id-{name}" for name in names)
    return "\n".join(lines)


def test_capture_member_view_and_real_healthy_metrics(geode):
    members = parse_list_members(geode["list members"][0])
    assert sorted(members) == ["loc1", "server1", "server2"]
    assert members["loc1"].endswith(":41000")
    assert members["server2"].endswith(":41002")
    outputs = {
        "list members": geode["list members"][0],
        "describe region --name=/partData": geode["describe region --name=/partData"][0],
        "show metrics --region=/partData --member=server1": geode["show metrics --region=/partData --member=server1"][0],
        "show metrics --region=/partData --member=server2": TimeoutError(),
        "list disk-stores": geode["list disk-stores"][0],
        "list gateways": geode["list gateways"][0],
    }
    adapter = GfshReadOnlyAdapter(runner=capture_runner(outputs))
    registration = RegionRegistration(PART, ("server1", "server2"), expected_configured_redundancy=1)
    report = verify_redundancy("test", "/partData", registration, adapter.collect_region("/partData", registration))
    assert (report["collection_status"], report["verdict"]) == ("PARTIAL", "UNKNOWN_PARTIAL_COVERAGE")
    assert report["per_member_errors"] == {"server2": "timeout"}
    assert report["observed_actual_redundancy"]["value"] == 1
    assert adapter.disk_store_status()["disk_stores"][0]["disk_store"] == "ds1"
    assert len(adapter.member_health()["members"]) == 3
    assert adapter.gateway_sender_backlog() == {"state": "not_configured", "senders": []}


@pytest.mark.parametrize("end_view", ["same", "changed", "timeout"])
def test_capture_degraded_when_expected_server_stopped(geode, end_view):
    outputs = {
        "describe region --name=/partData": geode["describe region --name=/partData"][1],
        "show metrics --region=/partData --member=server1": geode["show metrics --region=/partData --member=server1"][1],
    }
    end = {
        "same": geode["list members"][1], "changed": geode["list members"][0], "timeout": TimeoutError(),
    }[end_view]
    listing = iter([geode["list members"][1], end])

    def runner(command, timeout):
        return capture_runner({"list members": next(listing)} if command == "list members" else outputs)(command, timeout)

    adapter = GfshReadOnlyAdapter(runner=runner)
    registration = RegionRegistration(PART, ("server1", "server2"), expected_configured_redundancy=1)
    report = verify_redundancy("test", "/partData", registration, adapter.collect_region("/partData", registration))
    assert report["collection_status"] == ("PARTIAL" if end_view == "same" else "VIEW_CHANGED")
    assert report["verdict"] == "DEGRADED"
    assert report["missing_members"] == ["server2"]
    assert report["observed_actual_redundancy"]["value"] == 0
    assert report["observed_low_redundancy_buckets"]["value"] == 2


def test_capture_replicate_sentinel_and_explicit_live_host_absence(geode):
    describe = geode["describe region --name=/repData"][0].replace("server2\n                  server1", "server1")
    outputs = {
        "list members": geode["list members"][0],
        "describe region --name=/repData": describe,
        "show metrics --region=/repData --member=server1": geode["show metrics --region=/repData --member=server1"][0],
        "show metrics --region=/repData --member=server2": CommandOutput(
            1, "Unable to retrieve metrics : Region MBean for /repData on member server2 not found "
        ),
    }
    adapter = GfshReadOnlyAdapter(runner=capture_runner(outputs))
    registration = RegionRegistration(REP, ("server1", "server2"))
    report = verify_redundancy("test", "/repData", registration, adapter.collect_region("/repData", registration))
    assert (report["collection_status"], report["verdict"]) == ("COMPLETE", "DEGRADED")
    assert report["missing_members"] == []
    assert report["witnesses"][0]["replica_present"] is False
    assert report["observed_actual_redundancy"]["state"] == "not_applicable"


@pytest.mark.parametrize(("path", "kind"), [("/partAcc", PART), ("/repAcc", REP)])
def test_capture_accessors_even_when_registry_expected_storage(accessor_geode, path, kind):
    description = accessor_geode[f"describe region --name={path}"][0]
    assert parse_describe_region(description, path) == ({"host1": kind}, {"acc1"})
    if kind == PART:
        captured = accessor_geode["show metrics --region=/partAcc --member=acc1"][0]
        assert parse_region_metrics(captured, path, "acc1", kind).bucket_count == 0
    adapter = GfshReadOnlyAdapter(runner=capture_runner({
        "list members": member_table("host1", "acc1"),
        f"describe region --name={path}": description,
        f"show metrics --region={path} --member=host1": TimeoutError(),
    }))
    registration = RegionRegistration(kind, ("host1", "acc1"), expected_configured_redundancy=1 if kind == PART else None)
    report = verify_redundancy("test", path, registration, adapter.collect_region(path, registration))
    assert report["coverage_responded"] == 0
    assert report["accessor_members_observed"] == ["acc1"]


def test_capture_aggregate_and_missing_fields_are_unusable(geode):
    aggregate = geode["show metrics --region=/partData"][0]
    assert parse_region_metrics(aggregate, "/partData", "server1", PART).reason == AGGREGATE_ONLY
    sample = geode["show metrics --region=/partData --member=server1"][0]
    broken = "\n".join(line for line in sample.splitlines() if "actualRedundancy" not in line)
    assert parse_region_metrics(broken, "/partData", "server1", PART).reason == "missing_required_partition_fields"
    assert parse_region_metrics(sample, "/partData", "server2", PART).reason == "unattributed_member_metrics"


def test_member_view_failure_short_circuits_collection():
    adapter = GfshReadOnlyAdapter(runner=capture_runner({"list members": "Member Count : 2"}))
    registration = RegionRegistration(REP, ("server1",))
    assert adapter.collect_region("/test", registration) == MemberCollection(None, None)


def test_mutating_gfsh_and_argument_injection_never_reach_runner():
    adapter = GfshReadOnlyAdapter(runner=capture_runner({}))
    for command in ("shutdown", "stop server", "alter region", "list members", "rebalance"):
        with pytest.raises((TypeError, ValueError), match="allowlist"):
            adapter.run(command)
    for member in ("server1;shutdown", "server1 --file=x", "a\nb", "x$(shutdown)"):
        with pytest.raises(ValueError, match="Invalid arguments"):
            adapter.run(ReadOnlyOp.SHOW_REGION_METRICS, path="/test", member=member)
    with pytest.raises(ValueError):
        adapter.run(ReadOnlyOp.DESCRIBE_REGION, path="/test --name=/else")
    with pytest.raises(ValueError):
        GfshReadOnlyAdapter(locator="localhost[10334];shutdown")


@pytest.mark.parametrize(("queue", "state"), [("0", "observed"), ("7", "observed"), ("N/A", "unavailable")])
def test_gateway_sender_inventory_is_distinct_from_valid_queue_measurement(queue, state):
    adapter = GfshReadOnlyAdapter(runner=capture_runner({
        "list gateways": f"GatewaySender Id | Member | Queued Events\n--- | --- | ---\nwan | server1 | {queue}",
    }))
    assert adapter.gateway_sender_backlog()["state"] == state
    assert adapter.gateway_sender_backlog()["senders"][0]["queue_size"] == (int(queue) if queue.isdigit() else None)


REGION_BEAN = "GemFire:service=Region,name=/test,type=Member,member=server1"
AGGREGATE_BEAN = "GemFire:service=Region,name=/test,type=Distributed"
MEMBER_BEAN = "GemFire:type=Member,member=server1"


def _jolokia_endpoint(monkeypatch, mode):
    calls = []

    def http(request, timeout):
        assert request.get_method() == "POST"
        assert request.full_url == "https://jolokia.invalid/agent"
        assert timeout == 3
        payload = json.loads(request.data)
        calls.append(payload)
        bean = payload["mbean"]
        if payload["type"] == "search":
            if bean == "GemFire:type=Member,member=*":
                value = [MEMBER_BEAN]
            elif bean.startswith("GemFire:service=Region,name="):
                value = [] if mode == "aggregate" else [REGION_BEAN]
            elif bean.startswith("GemFire:service=GatewaySender,"):
                value = ["GemFire:service=GatewaySender,gatewaySender=wan,type=Member,member=server1"]
            elif bean.startswith("GemFire:service=DiskStore,"):
                value = ["GemFire:service=DiskStore,name=ds,type=Member,member=server1"]
            else:
                pytest.fail(f"Unexpected lookup {bean}")
        else:
            assert payload["type"] == "read"
            if bean == MEMBER_BEAN:
                value = {"Name": "server1", "Id": "member-id-server1"}
            elif bean == REGION_BEAN:
                if mode == "timeout":
                    raise TimeoutError()
                if mode == "http_503":
                    raise HTTPError(request.full_url, 503, "unavailable", {}, io.BytesIO())
                if mode == "aggregate":
                    return io.BytesIO(json.dumps({
                        "status": 404, "error_type": "javax.management.InstanceNotFoundException",
                    }).encode())
                if mode == "misattributed":
                    payload = {"mbean": AGGREGATE_BEAN}
                value = {
                    "RegionType": "PARTITION", "FullPath": "/test", "Member": "member-id-server1",
                    "LocalMaxMemory": 0 if mode == "accessor" else 100, "ConfiguredRedundancy": 1,
                    "ActualRedundancy": 1, "BucketCount": 2, "NumBucketsWithoutRedundancy": 0,
                }
            elif bean == AGGREGATE_BEAN:
                value = {"MemberCount": 1}
            elif bean.startswith("GemFire:service=GatewaySender,"):
                value = {"EventQueueSize": 0}
            elif bean.startswith("GemFire:service=DiskStore,"):
                value = {"TotalBytesOnDisk": 123}
            else:
                pytest.fail(f"Unexpected read {bean}")
            if "attribute" in payload:
                assert value.keys() <= set(payload["attribute"])
        return io.BytesIO(json.dumps({"status": 200, "value": value, "request": payload}).encode())

    monkeypatch.setattr("geode_diagnostics_mcp.adapters.urlopen", http)
    return calls


@pytest.mark.parametrize(
    ("mode", "verdict", "reason"),
    [
        ("ok", "HEALTHY", None),
        ("timeout", "UNKNOWN_PARTIAL_COVERAGE", "timeout"),
        ("http_503", "UNKNOWN_PARTIAL_COVERAGE", "http_503"),
        ("aggregate", "UNKNOWN_PARTIAL_COVERAGE", AGGREGATE_ONLY),
        ("misattributed", "UNKNOWN_PARTIAL_COVERAGE", AGGREGATE_ONLY),
        ("accessor", "UNKNOWN_PARTIAL_COVERAGE", "accessor_only_without_storage"),
    ],
)
def test_mock_http_jolokia_member_reads(monkeypatch, mode, verdict, reason):
    calls = _jolokia_endpoint(monkeypatch, mode)
    adapter = JolokiaMBeanAdapter("https://jolokia.invalid/agent", timeout=3)
    registration = RegionRegistration(PART, ("server1",), expected_configured_redundancy=1)
    report = verify_redundancy("test", "/test", registration, adapter.collect_region("/test", registration))
    assert report["verdict"] == verdict
    assert report["coverage_responded"] == int(reason is None)
    assert report["per_member_errors"] == ({"server1": reason} if reason else {})
    assert {payload["type"] for payload in calls} == {"read", "search"}


def test_jolokia_disk_and_gateway_read_attributes(monkeypatch):
    _jolokia_endpoint(monkeypatch, "ok")
    adapter = JolokiaMBeanAdapter("https://jolokia.invalid/agent", timeout=3)
    assert adapter.disk_store_status()["disk_stores"][0]["total_bytes_on_disk"] == 123
    assert adapter.gateway_sender_backlog()["senders"][0]["queue_size"] == 0


def test_simulator_injects_errors_without_altering_fixture():
    data = MemberCollection(("server1",), ("server1",), (MemberObservation("server1", REP, replica_present=True),))
    adapter = FaultInjectingSimulatorAdapter(
        collections={"/test": data}, faults={"server1": "timeout"}, fail_end=True,
        senders=({"sender_id": "id", "member": "server1", "queue_size": None},),
    )
    registration = RegionRegistration(REP, ("server1",))
    report = verify_redundancy("test", "/test", registration, adapter.collect_region("/test", registration))
    assert report["collection_status"] == "VIEW_CHANGED"
    assert report["per_member_errors"] == {"server1": "timeout"}
    assert data.observations[0].reason is None
    assert adapter.gateway_sender_backlog()["state"] == "unavailable"


def test_gfsh_explicit_absence_can_cover_all_live_hosts():
    adapter = GfshReadOnlyAdapter(runner=capture_runner({
        "list members": member_table("server1"),
        "describe region --name=/test": CommandOutput(1, "Region : /test not found"),
        "show metrics --region=/test --member=server1": CommandOutput(
            1, "Unable to retrieve metrics : Region MBean for /test on member server1 not found",
        ),
    }))
    registration = RegionRegistration(PART, ("server1",), expected_configured_redundancy=1)
    report = verify_redundancy("test", "/test", registration, adapter.collect_region("/test", registration))
    assert report["collection_status"] == "COMPLETE"
    assert report["verdict"] == "DEGRADED"
    assert report["observed_actual_redundancy"]["reason"] == "all_valid_responders_missing_region"


def test_gfsh_rejects_truncated_replicate_output():
    sample = parse_region_metrics("Metrics for region:/test On Member server1", "/test", "server1", REP)
    assert sample.reason == "missing_replicate_metrics"


def test_gfsh_keeps_an_unnamed_locator_in_the_view():
    members = parse_list_members("Member Count : 2\nName | Id\n--- | ---\n | locator-id [Coordinator]\na | member-id")
    assert members == {"locator-id": "locator-id", "a": "member-id"}


def test_jolokia_affirmative_membership_and_missing_beans_confirm_absence():
    def transport(request, _timeout):
        bean = request["mbean"]
        if request["type"] == "search":
            return {"status": 200, "value": [MEMBER_BEAN] if bean.startswith("GemFire:type=Member") else []}
        if bean == MEMBER_BEAN:
            return {"status": 200, "value": {"Name": "server1", "Id": "member-id"}}
        return {"status": 404, "error_type": "javax.management.InstanceNotFoundException"}

    adapter = JolokiaMBeanAdapter("https://jolokia.invalid/agent", transport=transport)
    registration = RegionRegistration(REP, ("server1",))
    report = verify_redundancy("test", "/test", registration, adapter.collect_region("/test", registration))
    assert (report["collection_status"], report["verdict"]) == ("COMPLETE", "DEGRADED")
    assert report["witnesses"] == [{"member_id": "server1", "reason": "replica_absent", "replica_present": False}]
