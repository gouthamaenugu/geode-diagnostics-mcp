import hashlib
import json
import os
import shlex
import subprocess
import sys
from pathlib import Path

import pytest

from geode_diagnostics_mcp.verifier import compare_parity

FIXTURES = Path(__file__).parent / "fixtures" / "parity"
GOLDENS = [
    (
        "partition-healthy", "COMPLETE", "HEALTHY", 10000, [],
        "098745df410df66f599bbb709304d9d2ada32bb815582eae178fd076614f093c",
    ),
    (
        "partition-empty", "COMPLETE", "HEALTHY", 10000, [],
        "2e445b5ad4dfde43371e30b6c1b2c37208ba6943aecd3ca49fad21166fd62f76",
    ),
    (
        "partition-partial-deficit", "PARTIAL", "DEGRADED", 6666, ["buckets_without_redundancy"],
        "5c5cb24186a1171f2b0466c82a55c7b2e13e62f1dfb23745f7c19b3fcc3b5e5b",
    ),
    (
        "replicate-absent", "COMPLETE", "DEGRADED", 10000, ["replica_absent"],
        "a99d52298da4d8030c2805b81d57da352035ce3ef54bbfc76d834e9a84de37ae",
    ),
    (
        "replicate-timeout", "ERROR", "UNKNOWN_PARTIAL_COVERAGE", 0, [],
        "1d0b70c8fb8777109d118177d49f8ad07e530eba09957b31be2453ecdd32e20d",
    ),
]


@pytest.fixture(scope="module")
def lean_bin():
    configured = os.environ.get("GEODE_DIAG_LEAN_BIN")
    path = Path(configured or "lean/.lake/build/bin/geode_diag_lean")
    if configured is None and not path.is_file():
        pytest.skip("Set GEODE_DIAG_LEAN_BIN to a built geode_diag_lean executable")
    assert path.is_file() and os.access(path, os.X_OK)
    return path.resolve()


@pytest.mark.parametrize(("fixture", "status", "verdict", "bps", "reasons", "digest"), GOLDENS)
def test_native_lean_receipt_parity(lean_bin, fixture, status, verdict, bps, reasons, digest):
    data = json.loads((FIXTURES / f"{fixture}.json").read_bytes())
    comparison = compare_parity(data, lean_bin)
    assert comparison["parity"], comparison["differences"]
    report = comparison["report"]
    assert (report["collection_status"], report["verdict"], report["coverage_bps"]) == (status, verdict, bps)
    assert [entry["reason"] for entry in report["witnesses"]] == reasons
    assert report["receipt_sha256"] == digest


def test_recomputed_digest_cannot_hide_a_sabotaged_native_witness(lean_bin, tmp_path):
    fixture = FIXTURES / "partition-partial-deficit.json"
    native = subprocess.run([str(lean_bin), str(fixture)], check=False, capture_output=True, timeout=10)
    assert native.returncode == 1
    original = json.loads(native.stdout)
    sabotaged = json.loads(native.stdout)
    sabotaged["witnesses"][0]["member_id"] = "forged-host"
    del sabotaged["receipt_sha256"]
    payload = json.dumps(sabotaged, sort_keys=True, separators=(",", ":"), ensure_ascii=True).encode()
    sabotaged["receipt_sha256"] = hashlib.sha256(payload).hexdigest()
    assert sabotaged["receipt_sha256"] != original["receipt_sha256"]
    assert sabotaged["verdict"] == original["verdict"]

    payload_file = tmp_path / "sabotaged.json"
    payload_file.write_text(
        json.dumps(sabotaged, sort_keys=True, separators=(",", ":"), ensure_ascii=True) + "\n",
        encoding="ascii",
    )
    wrapper = tmp_path / "fake-lean"
    wrapper.write_text(
        f"#!/bin/sh\ncat {shlex.quote(str(payload_file))}\nexit 1\n", encoding="utf-8",
    )
    wrapper.chmod(0o755)
    command = [
        sys.executable, "-m", "geode_diagnostics_mcp", "compare-parity",
        str(fixture), "--lean-bin", str(wrapper),
    ]
    mismatch = subprocess.run(command, check=False, capture_output=True, timeout=10)
    assert mismatch.returncode == 1, mismatch.stderr
    assert json.loads(mismatch.stdout)["differences"] == [
        "receipt_sha256", "witnesses", "canonical report",
    ]


def test_native_parity_for_invalid_wire_input_and_partition_absence(lean_bin):
    fixture = FIXTURES / "partition-empty.json"
    malformed = json.loads(fixture.read_bytes())
    malformed["observations"]["valid_partition"][0]["bucket_count"] = True
    comparison = compare_parity(malformed, lean_bin)
    assert comparison["parity"], comparison["differences"]
    assert comparison["report"]["verdict"] == "INVALID_REQUEST"

    absent = json.loads(fixture.read_bytes())
    absent["observations"]["valid_partition"] = [{"member_id": "a", "region_missing_on_host": True}]
    comparison = compare_parity(absent, lean_bin)
    assert comparison["parity"], comparison["differences"]
    assert comparison["report"]["verdict"] == "DEGRADED"
    assert comparison["report"]["witnesses"][0]["bucket_count"] is None


def test_empty_partition_with_missing_host_parity(lean_bin):
    fixture = FIXTURES / "partition-empty.json"
    partial_empty = json.loads(fixture.read_bytes())
    partial_empty["registry"]["expected_hosting_members"] = ["a", "b"]
    partial_empty["observations"]["missing_or_error"] = [{"member_id": "b", "reason": "timeout"}]
    comparison = compare_parity(partial_empty, lean_bin)
    assert comparison["parity"], comparison["differences"]
    report = comparison["report"]
    assert (report["collection_status"], report["verdict"], report["coverage_bps"]) == (
        "PARTIAL", "UNKNOWN_PARTIAL_COVERAGE", 5000,
    )
    assert report["witnesses"] == []
