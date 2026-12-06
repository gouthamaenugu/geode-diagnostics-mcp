from copy import deepcopy

import pytest

from geode_diagnostics_mcp.models import (
    ACCESSOR,
    AGGREGATE_ONLY,
    MemberCollection,
    MemberObservation,
    MetricValue,
    RegionType,
)
from geode_diagnostics_mcp.registry import (
    ClusterRegistry,
    InvalidRequest,
    RegionRegistration,
)
from geode_diagnostics_mcp.verifier import (
    build_lean_input,
    canonical_json,
    evaluate_lean_input,
    receipt_sha256,
    verify_redundancy,
)

PART, REP = RegionType.PARTITION, RegionType.REPLICATE
METRICS = ("configured_redundancy", "observed_low_redundancy_buckets", "observed_actual_redundancy")


def part(member="a", *, configured=1, actual=1, low=0, buckets=2):
    return MemberObservation(
        member, PART, configured_redundancy=configured, actual_redundancy=actual,
        num_buckets_without_redundancy=low, bucket_count=buckets,
    )


def replica(present=True):
    return MemberObservation("a", REP, replica_present=present)


def normalized(kind, hosts, samples, *, accessors=(), changed=False, no_start=False):
    registration = RegionRegistration(kind, hosts, accessors, 1 if kind == PART else None)
    collection = MemberCollection(None if no_start else hosts, None if changed else hosts, samples)
    return build_lean_input("demo", "/test", registration, collection)


@pytest.mark.parametrize(
    ("kind", "hosts", "samples", "changed", "status", "verdict", "coverage", "missing"),
    [
        (PART, ("a",), (part(),), False, "COMPLETE", "HEALTHY", 10000, []),
        (PART, ("a",), (part(actual=0, low=2),), False, "COMPLETE", "DEGRADED", 10000, []),
        (PART, ("a",), (part(actual=0, buckets=0),), False, "COMPLETE", "HEALTHY", 10000, []),
        (PART, ("a",), (part(actual=0),), False, "COMPLETE", "DEGRADED", 10000, []),
        (PART, ("a",), (part(configured=2, actual=2),), False, "COMPLETE", "DEGRADED", 10000, []),
        (REP, ("a",), (replica(),), False, "COMPLETE", "HEALTHY", 10000, []),
        (REP, ("a",), (replica(False),), False, "COMPLETE", "DEGRADED", 10000, []),
        (REP, ("a",), (MemberObservation("a", reason="timeout"),), False, "ERROR", "UNKNOWN_PARTIAL_COVERAGE", 0, ["a"]),
        (PART, ("a",), (), False, "ERROR", "UNKNOWN_PARTIAL_COVERAGE", 0, ["a"]),
        (PART, ("a", "b", "c"), (part(low=2), part("b")), False, "PARTIAL", "DEGRADED", 6666, ["c"]),
        (PART, ("a", "b", "c"), (part(),), False, "PARTIAL", "UNKNOWN_PARTIAL_COVERAGE", 3333, ["b", "c"]),
        (PART, ("a", "b"), (part(low=2),), True, "VIEW_CHANGED", "DEGRADED", 5000, ["b"]),
        (PART, ("a",), (part(),), True, "VIEW_CHANGED", "UNKNOWN_PARTIAL_COVERAGE", 10000, []),
        (PART, ("a",), (), True, "VIEW_CHANGED", "UNKNOWN_PARTIAL_COVERAGE", 0, ["a"]),
    ],
)
def test_truth_table(kind, hosts, samples, changed, status, verdict, coverage, missing):
    result = evaluate_lean_input(normalized(kind, hosts, samples, changed=changed))
    assert (result["collection_status"], result["verdict"]) == (status, verdict)
    assert result["coverage_bps"] == coverage
    assert result["coverage_ratio_text"] == f"{coverage // 10000}.{coverage % 10000:04}"
    assert result["missing_members"] == missing
    assert bool(result["witnesses"]) == (verdict == "DEGRADED")
    if kind == REP:
        assert all(result[key] == {"state": "not_applicable", "reason": "replicated_region"} for key in METRICS)
    elif not samples:
        assert all(result[key] == {"state": "unavailable", "reason": "no_valid_member_samples"} for key in METRICS)


def test_reductions_and_ordered_witnesses():
    absent = MemberObservation("d", PART, region_missing_on_host=True)
    samples = (absent, part("c", buckets=0, actual=0, low=8), part("b", configured=2), part(actual=2, low=3))
    result = evaluate_lean_input(normalized(PART, ("d", "c", "b", "a"), samples))
    assert result["configured_redundancy"] == {"state": "observed", "value": 1}
    assert result["observed_low_redundancy_buckets"] == {"state": "observed", "value": 8}
    assert result["observed_actual_redundancy"] == {"state": "observed", "value": 1}
    assert [entry["member_id"] for entry in result["witnesses"]] == ["a", "b", "c", "d"]
    assert result["witnesses"][1]["reason"] == "configured_redundancy_mismatch"
    assert result["witnesses"][1]["expected_configured_redundancy"] == 1
    assert result["witnesses"][-1]["reason"] == "region_missing_on_host"


def test_partition_all_absent_keeps_configured_only():
    sample = MemberObservation("a", PART, region_missing_on_host=True)
    result = evaluate_lean_input(normalized(PART, ("a",), (sample,)))
    assert (result["collection_status"], result["verdict"]) == ("COMPLETE", "DEGRADED")
    assert result["configured_redundancy"] == {"state": "observed", "value": 1}
    for key in METRICS[1:]:
        assert result[key] == {"state": "unavailable", "reason": "all_valid_responders_missing_region"}


def test_accessors_and_unexpected_responders_do_not_count():
    samples = (part("accessor"), part("other"), MemberObservation("a", reason=ACCESSOR))
    result = evaluate_lean_input(normalized(PART, ("a",), samples, accessors=("accessor",)))
    assert result["accessor_members_observed"] == ["a", "accessor"]
    assert result["unexpected_members"] == ["other"]
    assert result["missing_members"] == ["a"]
    assert result["coverage_responded"] == 0
    assert result["per_member_errors"]["a"] == ACCESSOR


@pytest.mark.parametrize("bad_value", [None, True, -1, 2.5])
def test_required_partition_fields(bad_value):
    result = evaluate_lean_input(normalized(PART, ("a",), (part(actual=bad_value),)))
    assert result["per_member_errors"] == {"a": "missing_or_invalid_partition_fields"}
    assert result["coverage_responded"] == 0


def test_missing_replica_present_is_not_a_confirmed_absence():
    result = evaluate_lean_input(normalized(REP, ("a",), (MemberObservation("a", REP),)))
    assert result["per_member_errors"] == {"a": "missing_replica_present"}
    assert result["verdict"] == "UNKNOWN_PARTIAL_COVERAGE"


def test_aggregate_and_start_failure_do_not_count():
    aggregate = MemberObservation("a", reason=AGGREGATE_ONLY)
    result = evaluate_lean_input(normalized(PART, ("a",), (aggregate,)))
    assert result["per_member_errors"] == {"a": AGGREGATE_ONLY}
    assert result["coverage_responded"] == 0
    result = evaluate_lean_input(normalized(PART, ("a",), (part(low=2),), no_start=True))
    assert result["coverage_responded"] == 0
    assert result["membership_changed"] is False
    assert result["witnesses"] == []


def test_duplicate_consistent_observations_are_idempotent_but_conflicts_are_missing():
    repeated = evaluate_lean_input(normalized(PART, ("a",), (part(), part())))
    conflicting = evaluate_lean_input(normalized(PART, ("a",), (part(), part(low=2))))
    assert repeated["coverage_responded"] == 1
    assert conflicting["per_member_errors"] == {"a": "conflicting_duplicate_observation"}


@pytest.mark.parametrize(
    ("kind", "hosts", "accessors", "redundancy"),
    [
        (PART, (), (), 1),
        (PART, ("a", "a"), (), 1),
        (PART, ("a",), ("b", "b"), 1),
        (PART, ("a",), ("a",), 1),
        (PART, ("a",), (), None),
        (PART, ("a",), (), True),
        (PART, ("a",), (), -1),
        (REP, ("a",), (), 1),
        ("INVALID", ("a",), (), None),
        (PART, ("a; shutdown",), (), 1),
    ],
)
def test_registry_rejects_invalid_registration(kind, hosts, accessors, redundancy):
    with pytest.raises(ValueError):
        RegionRegistration(kind, hosts, accessors, redundancy)


def test_invalid_request_truth_table():
    registry = ClusterRegistry({"demo": {"/test": RegionRegistration(REP, ("a",))}})
    with pytest.raises(InvalidRequest):
        registry.region("demo", "/unregistered")
    with pytest.raises(InvalidRequest):
        registry.region("unknown", "/test")
    result = verify_redundancy("demo", "/unregistered", None)
    assert (result["collection_status"], result["verdict"], result["exit_code"]) == ("ERROR", "INVALID_REQUEST", 3)
    assert result["coverage_ratio_text"] == "0.0000"
    data = normalized(PART, ("a",), (part(),))
    data["registry"]["expected_hosting_members"] = ["a", "a"]
    result = evaluate_lean_input(data)
    assert result["verdict"] == "INVALID_REQUEST"
    assert result["missing_members"] == ["a"]


def test_canonical_receipt_excludes_its_digest_and_is_order_independent():
    first = evaluate_lean_input(normalized(PART, ("b", "a"), (part("b"), part())))
    second = evaluate_lean_input(normalized(PART, ("a", "b"), (part(), part("b"))))
    assert first == second
    assert first["receipt_sha256"] == receipt_sha256(second)
    assert canonical_json({"z": "é", "a": "\n"}) == b'{"a":"\\n","z":"\\u00e9"}'
    updated = deepcopy(first)
    updated["receipt_sha256"] = "incorrect"
    assert receipt_sha256(updated) == first["receipt_sha256"]
    updated["configured_redundancy"]["value"] = 5
    assert receipt_sha256(updated) != first["receipt_sha256"]
    assert receipt_sha256({"z": "é", "a": 1}) == "a1efe949872d8f37ca353d1590a3e89d159de89b315b1096f10e4d25498da8c2"


def test_metric_value_discriminates_observed_values_from_reasons():
    assert MetricValue("observed", 0).as_dict() == {"state": "observed", "value": 0}
    with pytest.raises(ValueError):
        MetricValue("observed", True)
    with pytest.raises(ValueError):
        MetricValue("unavailable", 0, "missing")
    with pytest.raises(ValueError):
        MetricValue("not_applicable")
