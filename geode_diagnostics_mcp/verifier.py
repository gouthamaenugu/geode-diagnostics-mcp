"""Normalize collected evidence and evaluate the redundancy truth table."""

import json
import subprocess
from hashlib import sha256
from pathlib import Path

from .models import (
    ACCESSOR,
    PARTITION_FIELDS,
    MemberCollection,
    MetricValue,
    RegionType,
    is_count,
)
from .registry import RegionRegistration

INPUT_SCHEMA = "geode.diag.input.v1"
RECEIPT_SCHEMA = "geode.diag.receipt.v1"
EXIT_CODES = {
    "HEALTHY": 0, "DEGRADED": 1, "UNKNOWN_PARTIAL_COVERAGE": 2, "INVALID_REQUEST": 3,
}


def canonical_json(value: object) -> bytes:
    return json.dumps(
        value, sort_keys=True, separators=(",", ":"), ensure_ascii=True, allow_nan=False
    ).encode("utf-8")


def receipt_sha256(receipt: dict) -> str:
    return sha256(
        canonical_json({key: value for key, value in receipt.items() if key != "receipt_sha256"})
    ).hexdigest()


def build_lean_input(
    cluster_alias: str,
    region_path: str,
    registration: RegionRegistration | None,
    collection: MemberCollection | None = None,
    *,
    evidence_source: str = "",
    sample_time: str = "",
) -> dict:
    """Marshal attributable samples and collection errors to the versioned Lean input."""
    observations = {
        "valid_partition": [],
        "valid_replicate": [],
        "missing_or_error": [],
        "accessor_observed": [],
        "unexpected_responder": [],
    }
    if collection and collection.start_members is not None:
        for sample in sorted(collection.observations, key=lambda row: row.member_id):
            member = {"member_id": sample.member_id}
            if sample.reason == ACCESSOR:
                observations["accessor_observed"].append(sample.member_id)
            elif sample.reason is not None:
                observations["missing_or_error"].append({**member, "reason": sample.reason})
            elif sample.region_type == RegionType.PARTITION:
                observations["valid_partition"].append({
                    **member, "region_missing_on_host": sample.region_missing_on_host,
                    **{
                        field: value if type(value) is int else None
                        for field, value in sample.partition_values().items()
                    },
                })
            elif sample.region_type == RegionType.REPLICATE:
                observations["valid_replicate"].append({
                    **member, "replica_present": (
                        sample.replica_present if type(sample.replica_present) is bool else None
                    ),
                })
            else:
                observations["missing_or_error"].append({**member, "reason": "region_type_mismatch"})
    return {
        "schema_version": INPUT_SCHEMA,
        "sample_time": sample_time,
        "cluster_alias": cluster_alias,
        "region_path": region_path,
        "evidence_source": evidence_source,
        "registry": {
            "allowlisted": registration is not None,
            "region_type": registration.region_type.value if registration else "UNKNOWN",
            "expected_hosting_members": list(registration.expected_hosting_members) if registration else [],
            "expected_accessor_members": list(registration.expected_accessor_members) if registration else [],
            "expected_configured_redundancy": (
                registration.expected_configured_redundancy if registration else None
            ),
        },
        "membership_changed": collection.membership_changed if collection else False,
        "observations": observations,
    }


def _witnesses(region_type: str, samples: list[dict], expected: int | None) -> list[dict]:
    witnesses = []
    for sample in samples:
        if region_type == RegionType.REPLICATE:
            reason = "replica_absent" if sample["replica_present"] is False else None
        elif sample["region_missing_on_host"]:
            reason = "region_missing_on_host"
        elif sample["configured_redundancy"] != expected:
            reason = "configured_redundancy_mismatch"
        elif sample["num_buckets_without_redundancy"] > 0:
            reason = "buckets_without_redundancy"
        elif sample["bucket_count"] > 0 and sample["actual_redundancy"] < sample["configured_redundancy"]:
            reason = "actual_below_configured_redundancy"
        else:
            reason = None
        if reason is not None:
            witness = {**sample, "reason": reason}
            if region_type == RegionType.PARTITION:
                witness = {
                    **dict.fromkeys(PARTITION_FIELDS),
                    **witness,
                    "expected_configured_redundancy": expected,
                }
            witnesses.append(witness)
    return witnesses


def _metrics(region_type: str, samples: list[dict], expected: int | None, valid: bool) -> tuple[dict, dict, dict]:
    if not valid:
        value = MetricValue("unavailable", reason="invalid_request").as_dict()
        return value, value.copy(), value.copy()
    if region_type == RegionType.REPLICATE:
        value = MetricValue("not_applicable", reason="replicated_region").as_dict()
        return value, value.copy(), value.copy()
    if not samples:
        value = MetricValue("unavailable", reason="no_valid_member_samples").as_dict()
        return value, value.copy(), value.copy()

    configured = MetricValue("observed", expected).as_dict()
    present = [sample for sample in samples if not sample["region_missing_on_host"]]
    if not present:
        value = MetricValue("unavailable", reason="all_valid_responders_missing_region").as_dict()
        return configured, value, value.copy()

    bucket_hosts = [sample for sample in present if sample["bucket_count"] > 0]
    low_buckets = max(sample["num_buckets_without_redundancy"] for sample in present)
    actual = min(sample["actual_redundancy"] for sample in bucket_hosts or present)
    return configured, MetricValue("observed", low_buckets).as_dict(), MetricValue("observed", actual).as_dict()


def _accessor(row: dict, accessors: set[str]) -> bool:
    return (
        row["member_id"] in accessors or row.get("accessor_only") is True
        or type(row.get("local_max_memory")) is int and row["local_max_memory"] == 0
    )


def _classification(kind: str, member: str, accessors: set[str], observations: dict) -> tuple[dict | None, str]:
    errors = set()
    fallbacks = set()
    candidates = []
    for row in observations.get("missing_or_error", []):
        owner = row.get("member_id")
        error = row["reason"]
        if row.get("detail"):
            error = f"{error}: {row['detail']}"
        if owner == member:
            errors.add(error)
        elif not owner:
            fallbacks.add(error)
    if member in observations.get("accessor_observed", []):
        errors.add(ACCESSOR)
    if member in observations.get("unexpected_responder", []):
        errors.add("unexpected_responder_conflict")

    for key, region_type in (("valid_partition", RegionType.PARTITION), ("valid_replicate", RegionType.REPLICATE)):
        for row in observations.get(key, []):
            if row["member_id"] != member:
                continue
            if _accessor(row, accessors):
                errors.add(ACCESSOR)
            elif region_type != kind:
                errors.add("region_type_mismatch")
            elif kind == RegionType.REPLICATE:
                if type(row.get("replica_present")) is bool:
                    candidates.append({"member_id": member, "replica_present": row["replica_present"]})
                else:
                    errors.add("missing_replica_present")
            elif row.get("region_missing_on_host") is True:
                candidates.append({"member_id": member, "region_missing_on_host": True})
            elif all(is_count(row.get(field)) for field in PARTITION_FIELDS):
                candidates.append({
                    "member_id": member, "region_missing_on_host": False,
                    **{field: row[field] for field in PARTITION_FIELDS},
                })
            else:
                errors.add("missing_or_invalid_partition_fields")

    if errors:
        return None, min(errors)
    if not candidates:
        return None, min(fallbacks, default="no_response")
    if any(candidate != candidates[0] for candidate in candidates[1:]):
        return None, "conflicting_duplicate_observation"
    return candidates[0], ""


def _other_members(expected: list[str], accessors: set[str], observations: dict) -> tuple[list[str], list[str]]:
    observed = set(observations.get("accessor_observed", []))
    unexpected = set()
    for key in ("valid_partition", "valid_replicate"):
        for row in observations.get(key, []):
            target = observed if _accessor(row, accessors) else unexpected
            target.add(row["member_id"])
    remaining = set(observations.get("unexpected_responder", []))
    remaining.update(row.get("member_id") for row in observations.get("missing_or_error", []))
    observed.update(remaining & accessors)
    unexpected.update(remaining)
    return sorted(observed - {""}), sorted(unexpected.difference(expected, accessors, {"", None}))


def _typed(value, kind: type):
    if type(value) is not kind:
        raise TypeError(f"Expected {kind.__name__} in diagnostic input")
    if kind is str:
        if "\x00" in value:
            raise ValueError("NUL in diagnostic input")
        value.encode("utf-8")
    return value


def _decode_input(data: dict) -> dict:
    """Check the native wire types and normalize optional member references."""
    _typed(data, dict)
    if data["schema_version"] != INPUT_SCHEMA:
        raise ValueError(f"Expected schema_version {INPUT_SCHEMA}")
    for field in ("sample_time", "cluster_alias", "region_path", "evidence_source"):
        _typed(data[field], str)
    _typed(data["membership_changed"], bool)
    registry = _typed(data["registry"], dict)
    _typed(registry["allowlisted"], bool)
    _typed(registry["region_type"], str)
    redundancy = registry.get("expected_configured_redundancy")
    if redundancy is not None and _typed(redundancy, int) < 0:
        raise ValueError("Negative expected redundancy")
    for field in ("expected_hosting_members", "expected_accessor_members"):
        values = registry["expected_hosting_members"] if field == "expected_hosting_members" else registry.get(field)
        if field == "expected_accessor_members" and values is None:
            continue
        for value in _typed(values, list):
            _typed(value, str)

    observations = _typed(data["observations"], dict)
    decoded = {}
    fields_by_list = {
        "valid_partition": dict.fromkeys(PARTITION_FIELDS, int) | {
            "region_missing_on_host": bool, "accessor_only": bool, "local_max_memory": int,
        },
        "valid_replicate": {"replica_present": bool, "accessor_only": bool, "local_max_memory": int},
        "missing_or_error": {"member_id": str, "detail": str},
    }
    for name, fields in fields_by_list.items():
        values = observations.get(name)
        rows = [] if values is None else _typed(values, list)
        for row in rows:
            _typed(row, dict)
            required = "reason" if name == "missing_or_error" else "member_id"
            if not _typed(row[required], str):
                raise ValueError(f"Empty {required} in diagnostic input")
            for field, kind in fields.items():
                if row.get(field) is not None:
                    _typed(row[field], kind)
        decoded[name] = rows
    for name in ("accessor_observed", "unexpected_responder"):
        values = observations.get(name)
        decoded[name] = [] if values is None else [
            _typed(value["member_id"] if isinstance(value, dict) else value, str)
            for value in _typed(values, list)
        ]
    return {
        **data,
        "registry": {**registry, "expected_accessor_members": registry.get("expected_accessor_members") or []},
        "observations": decoded,
    }


def evaluate_lean_input(data: dict) -> dict:
    """Independently evaluate a geode.diag.input.v1 request."""
    try:
        data = _decode_input(data)
    except (KeyError, TypeError, ValueError):
        data = build_lean_input("", "", None)
    registry = data["registry"]
    region_type = registry["region_type"]
    if region_type not in (RegionType.PARTITION, RegionType.REPLICATE):
        region_type = "UNKNOWN"
    hosts = registry.get("expected_hosting_members", [])
    accessor_list = registry.get("expected_accessor_members", [])
    expected = sorted(set(hosts))
    accessors = set(accessor_list)
    expected_redundancy = registry.get("expected_configured_redundancy")
    valid_redundancy = (
        is_count(expected_redundancy) if region_type == RegionType.PARTITION
        else expected_redundancy is None and region_type == RegionType.REPLICATE
    )
    valid = (
        bool(data.get("cluster_alias")) and bool(data.get("region_path"))
        and registry.get("allowlisted") is True and bool(expected)
        and len(expected) == len(hosts) and len(accessors) == len(accessor_list)
        and all(expected) and all(accessors) and accessors.isdisjoint(expected)
        and valid_redundancy
    )
    observations = data.get("observations", {})
    observed_accessors, unexpected = _other_members(expected, accessors, observations)
    changed = data.get("membership_changed", False)
    samples = []
    errors = {}
    if valid:
        for member in expected:
            sample, error = _classification(region_type, member, accessors, observations)
            if sample is None:
                errors[member] = error
            else:
                samples.append(sample)
    responded = len(samples)
    witnesses = _witnesses(region_type, samples, expected_redundancy)
    if not valid:
        status, verdict = "ERROR", "INVALID_REQUEST"
    else:
        if changed:
            status = "VIEW_CHANGED"
        elif not samples:
            status = "ERROR"
        else:
            status = "PARTIAL" if errors else "COMPLETE"
        if witnesses:
            verdict = "DEGRADED"
        else:
            verdict = "HEALTHY" if status == "COMPLETE" else "UNKNOWN_PARTIAL_COVERAGE"

    configured, low_buckets, actual = _metrics(region_type, samples, expected_redundancy, valid)
    bps = (responded * 10000) // len(expected) if expected else 0
    receipt = {
        "schema_version": RECEIPT_SCHEMA,
        "sample_time": data.get("sample_time", ""),
        "cluster_alias": data.get("cluster_alias", ""),
        "region_path": data.get("region_path", ""),
        "evidence_source": data.get("evidence_source", ""),
        "region_type": region_type,
        "collection_status": status,
        "verdict": verdict,
        "exit_code": EXIT_CODES[verdict],
        "membership_changed": changed,
        "coverage_responded": responded,
        "coverage_expected": len(expected),
        "coverage_bps": bps,
        "coverage_ratio_text": f"{bps // 10000}.{bps % 10000:04d}",
        "expected_members": expected,
        "responded_members": [sample["member_id"] for sample in samples],
        "missing_members": list(errors) if valid else expected,
        "per_member_errors": errors,
        "unexpected_members": unexpected,
        "accessor_members_observed": observed_accessors,
        "witnesses": witnesses,
        "configured_redundancy": configured,
        "observed_low_redundancy_buckets": low_buckets,
        "observed_actual_redundancy": actual,
    }
    receipt["receipt_sha256"] = receipt_sha256(receipt)
    return receipt


def verify_redundancy(
    cluster_alias: str,
    region_path: str,
    registration: RegionRegistration | None,
    collection: MemberCollection | None = None,
    *,
    evidence_source: str = "",
) -> dict:
    return evaluate_lean_input(
        build_lean_input(cluster_alias, region_path, registration, collection, evidence_source=evidence_source)
    )


def compare_parity(data: dict, lean_bin: str | Path, *, timeout: float = 30) -> dict:
    """Compare all report fields, receipt integrity and canonical bytes against native Lean."""
    python_report = evaluate_lean_input(data)
    result = subprocess.run(
        [str(Path(lean_bin).resolve(strict=True))],
        input=canonical_json(data) + b"\n",
        capture_output=True,
        timeout=timeout,
        check=False,
    )
    try:
        lean_report = json.loads(result.stdout)
    except (ValueError, UnicodeError) as exc:
        raise ValueError(f"Lean produced invalid JSON (exit {result.returncode})") from exc
    if not isinstance(lean_report, dict):
        raise TypeError(f"Invalid Lean parity result (exit {result.returncode})")

    differences = [
        key for key in sorted(python_report.keys() | lean_report.keys())
        if key not in python_report
        or key not in lean_report
        or canonical_json(python_report[key]) != canonical_json(lean_report[key])
    ]
    if result.returncode != python_report["exit_code"]:
        differences.append("Lean exit code")
    if lean_report.get("receipt_sha256") != receipt_sha256(lean_report):
        differences.append("invalid Lean receipt digest")
    if canonical_json(python_report) != result.stdout.removesuffix(b"\n"):
        differences.append("canonical report")
    return {"parity": not differences, "differences": differences, "report": python_report}
