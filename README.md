# geode-diagnostics-mcp

[![CI](https://github.com/gouthamaenugu/geode-diagnostics-mcp/actions/workflows/ci.yml/badge.svg)](https://github.com/gouthamaenugu/geode-diagnostics-mcp/actions/workflows/ci.yml)
[![PyPI](https://img.shields.io/pypi/v/geode-diagnostics-mcp.svg)](https://pypi.org/project/geode-diagnostics-mcp/)
[![License: Apache-2.0](https://img.shields.io/badge/License-Apache_2.0-blue.svg)](LICENSE)
[![Lean 4.35.0](https://img.shields.io/badge/Lean-4.35.0_(Pure_Core)-purple.svg)](lean/lean-toolchain)
[![MCP 2025-11-25](https://img.shields.io/badge/MCP-2025--11--25-10B981.svg)](pyproject.toml)
[![M8ven Score](https://m8ven.ai/badge/mcp/gouthamaenugu-geode-diagnostics-mcp-94cdgz?v=5cd09dec985866ef8d6912c42954eb31)](https://m8ven.ai/mcp/gouthamaenugu-geode-diagnostics-mcp-94cdgz?s=readme)
[![Geode Diagnostics MCP on mcprush](https://mcprush.com/badge/geode-diagnostics-mcp/score.svg)](https://mcprush.com/to/geode-diagnostics-mcp?ref=badge)
[![Glama MCP](https://img.shields.io/badge/Glama-MCP_Listing-6366F1.svg)](https://glama.ai/mcp/servers/gouthamaenugu/geode-diagnostics-mcp)
[![DOI](https://zenodo.org/badge/github/1485490251.svg)](https://doi.org/10.5281/zenodo.25037105)
[![Indexed on TensorBlock MCP Index](https://mcp-index.tensorblock.co/v1/servers/github-gouthamaenugu-geode-diagnostics-mcp-c9f971e1/badge.svg)](https://www.tensorblock.co/mcp/servers/github-gouthamaenugu-geode-diagnostics-mcp-c9f971e1)


`geode-diagnostics-mcp` is a read-only Apache Geode Diagnostics MCP Server featuring **explicit partial-member coverage honesty** — unreachable, timed-out, aggregate-only, or accessor-only observations can never collapse into `HEALTHY` or fabricate a zero bucket deficit — backed by a pure core Lean 4 (`v4.35.0`) formal proof and native Python/Lean parity checks.

## Try It in 10 Seconds (`uvx`)

```sh
# Emit a SHA-256 canonical redundancy receipt against the built-in offline demo cluster:
uvx geode-diagnostics-mcp check-redundancy demo /partData
# -> {"collection_status":"COMPLETE","coverage_bps":10000,"verdict":"HEALTHY","exit_code":0,...}
```

```mermaid
flowchart LR
    Client["MCP Client (Claude / Cursor / Agent)"] -->|stdio JSON-RPC| Server["Read-Only MCP Server (4 annotated tools)"]
    Server --> Registry["Allowlisted Cluster & Member Roster"]
    Registry --> Adapter["Read-Only Adapter (gfsh / Jolokia / Simulator)"]
    Adapter --> Verifier["Lean 4 Verified Coverage Honesty Verifier (0 sorry)"]
    Verifier --> Verdict["HEALTHY | DEGRADED | UNKNOWN_PARTIAL_COVERAGE + SHA-256 Receipt"]
```

## Architecture & Motivation

In a partitioned Apache Geode cluster, an operator asking whether `/partData` is healthy can be misled in three common ways:

1. **Responded-only aggregation during a partition:** If `server1` and `server2` respond with `numBucketsWithoutRedundancy = 0` while `server3` times out, taking `max`/`min` over responded members alone falsely reports `HEALTHY`, even if `server3` is down or holds under-redundant buckets.
2. **Aggregate-only or disappeared members:** Apache Geode `1.14.4` `DistributedRegionMXBean`, cluster-wide `gfsh show metrics --region=/partData` (without `--member=`), and Management REST `/management/v1/regions` omit per-member `configuredRedundancy` and `actualRedundancy`; stopping `server2` also removes it from live `Hosting Members` in `describe region`. Measuring coverage strictly against a registered `expected_hosting_members` roster prevents silent host disappearance and zero-fabrication.
3. **Accessor impersonation & replicated sentinels:** `gfsh show metrics --region=/partAcc --member=acc1` on a `PARTITION_PROXY_REDUNDANT` accessor still prints `configuredRedundancy = 1, actualRedundancy = 0, numBucketsWithoutRedundancy = 0, bucketCount = 0`, while `REPLICATE` regions emit `-1` across bucket metrics. The verifier filters accessors (`Accessor Members` / `local-max-memory = 0`), reports `REPLICATE` bucket metrics strictly as `not_applicable`, and separates `observed`, `unavailable`, and `not_applicable` metric states.

### Worked Example (`partition-partial-deficit.json`)

```sh
geode-diagnostics-mcp compare-parity \
  --lean-bin lean/.lake/build/bin/geode_diag_lean \
  tests/fixtures/parity/partition-partial-deficit.json
```

When hosts `a`, `b`, and `c` are expected (`expected_configured_redundancy = 1`), `a` reports `num_buckets_without_redundancy = 2`, `b` is healthy, and `c` times out:
- `collection_status`: `"PARTIAL"` (not `"COMPLETE"`)
- `verdict`: `"DEGRADED"` (`exit_code`: `1`) — observed degradation is preserved alongside explicit partial coverage
- `coverage_responded`: `2`, `coverage_expected`: `3`, `coverage_bps`: `6666`, `coverage_ratio_text`: `"0.6666"`
- `missing_members`: `["c"]`, `per_member_errors`: `{"c": "timeout"}`
- `witnesses`: `[{"actual_redundancy": 1, "bucket_count": 2, "configured_redundancy": 1, "expected_configured_redundancy": 1, "member_id": "a", "num_buckets_without_redundancy": 2, "reason": "buckets_without_redundancy", "region_missing_on_host": false}]`
- `parity`: `true` (Python and `geode_diag_lean` produce identical canonical bytes and `receipt_sha256`: `5c5cb24186a1171f2b0466c82a55c7b2e13e62f1dfb23745f7c19b3fcc3b5e5b`)

On a `REPLICATE` timeout (`tests/fixtures/parity/replicate-timeout.json`), `collection_status` is `"ERROR"`, `verdict` is `"UNKNOWN_PARTIAL_COVERAGE"` (`exit_code = 2`), and `configured_redundancy`, `observed_low_redundancy_buckets`, and `observed_actual_redundancy` are all `{"reason": "replicated_region", "state": "not_applicable"}`.

## Formal Verification Core

[`lean/`](lean/) uses pure core Lean 4 pinned to `leanprover/lean4:v4.35.0` with zero external Lean packages and zero Mathlib (`"packages": []` in [Lake manifest](lean/lake-manifest.json)).

```sh
cd lean
lake build
lake env lean -DwarningAsError=true GeodeDiagnostics/AxiomCheck.lean
```

`lake build` compiles `GeodeDiagnostics` and the native parity executable `geode_diag_lean` with `-DwarningAsError=true`. [`AxiomCheck.lean`](lean/GeodeDiagnostics/AxiomCheck.lean) audits 936 `GeodeDiagnostics` constants, 4,596 transitive dependencies, and 23 required/negative theorems; all depend strictly on `{propext, Quot.sound, Classical.choice}` with `0 sorry`. CI also injects `axiom GeodeDiagnostics.injectedAxiom : False` to verify the audit script fails elaboration on unauthorized axioms.

| Theorem | What it establishes |
| --- | --- |
| [`partial_or_view_changed_never_healthy`](lean/GeodeDiagnostics/Proofs.lean#L294) | Whenever `collectionStatus ≠ .COMPLETE` (missing/timed-out host, all-error, view changed, or invalid input), `verdict ≠ .HEALTHY`. |
| [`no_valid_responses_unknown`](lean/GeodeDiagnostics/Proofs.lean#L331) | A valid request with zero valid host samples never produces a fabricated deficit or `HEALTHY`; `verdict = .UNKNOWN_PARTIAL_COVERAGE`. |
| [`deficit_preserved_under_partial_coverage`](lean/GeodeDiagnostics/Proofs.lean#L350) | Positive deficit evidence on a responding host dominates to `.DEGRADED` while preserving `missingMembers ≠ []` and `PARTIAL`/`VIEW_CHANGED`. |
| [`confirmed_complete_deficit_degraded`](lean/GeodeDiagnostics/Proofs.lean#L375) | Complete affirmative evidence of replica absence or partition deficit yields `COMPLETE` + `DEGRADED`. |
| [`replicate_all_metrics_not_applicable`](lean/GeodeDiagnostics/Proofs.lean#L394) | Every valid `REPLICATE` query reports `.notApplicable "replicated_region"` across all three bucket/redundancy metrics. |
| [`partition_no_sample_unavailable`](lean/GeodeDiagnostics/Proofs.lean#L405) | Valid `PARTITION` requests with zero valid samples report `.unavailable "no_valid_member_samples"`, never `0`. |
| [`same_view_degradation_dominance`](lean/GeodeDiagnostics/Proofs.lean#L606) | Under fixed expected hosts and stable view, adding a deficit witness dominates to `.DEGRADED` and dropping responses from a non-healthy state never yields `.HEALTHY`. |
| [`read_only_tool_capability_isolation`](lean/GeodeDiagnostics/Proofs.lean#L656) & [`mutating_gfsh_rejected`](lean/GeodeDiagnostics/Proofs.lean#L693) | All 4 MCP tools map into closed algebraic `ReadOnlyOp`; mutating `gfsh` verbs (`create`, `destroy`, `alter`, `rebalance`, `put`, `remove`, `clear`, `stop`, `shutdown`, `deploy`, `undeploy`, `import`, `export`) fail `parseReadOnlyGfsh = none`. |
| [`naive_responded_only_counterexample`](lean/GeodeDiagnostics/Proofs.lean#L784) | Constructive 3-member partition counterexample where a naive responded-only aggregator outputs `.HEALTHY` while the sound verifier returns `.UNKNOWN_PARTIAL_COVERAGE`. |
| [`aggregate_only_zero_coverage_unknown`](lean/GeodeDiagnostics/NegativeFixtures.lean#L57) & [`accessor_impersonation_rejected`](lean/GeodeDiagnostics/NegativeFixtures.lean#L105) | Aggregate-only responses yield zero valid host coverage (`UNKNOWN_PARTIAL_COVERAGE`); accessor members cannot impersonate data hosts. |

## MCP Tools & Adapters

The stdio MCP server (`mcp==2.3.0`, protocol `2025-11-25`) logs strictly to `stderr`, keeps `stdout` exclusively for newline-delimited JSON-RPC 2.0, and exposes four read-only tools annotated with explicit MCP `ToolAnnotations` (`readOnlyHint=True`, `destructiveHint=False`, `idempotentHint=True`, `openWorldHint=False`):

- `get_region_redundancy(cluster_alias, region_path)` — allowlist-checked per-host redundancy evaluation and SHA-256 receipt
- `get_member_health(cluster_alias)` — online member roster at sample time
- `get_gateway_sender_backlog(cluster_alias)` — reports `not_configured` when no gateway senders exist and `unavailable` if queue depth is unmeasured
- `get_disk_store_status(cluster_alias)` — per-member disk store presence and usage where exposed

Example MCP client (`stdio`) server entry:

```json
{
  "mcpServers": {
    "geode-diagnostics-mcp": {
      "command": "uvx",
      "args": ["geode-diagnostics-mcp", "serve"],
      "env": {
        "GEODE_DIAGNOSTICS_CONFIG": "/path/to/clusters.json"
      }
    }
  }
}
```

Three pluggable adapters implement `DiagnosticsAdapter`:
1. `GfshReadOnlyAdapter` — builds strictly allowlisted `list members`, `describe region`, `show metrics --region=... --member=...`, `list gateways`, and `list disk-stores` commands and parses captured Apache Geode `1.14.4` outputs (`tests/fixtures/geode_1_14_4_capture.txt` and `tests/fixtures/geode_1_14_4_accessor_capture.txt`), capturing child stdout in-memory so noisy subprocesses cannot corrupt MCP framing.
2. `JolokiaMBeanAdapter` — queries allowlisted `GemFire:service=Region,name=...,type=Member,member=...` read-only MBean attributes over HTTP(S), rejecting `DistributedRegionMXBean` aggregate redirects as `aggregate_only_no_member_attribution`.
3. `FaultInjectingSimulatorAdapter` — deterministic simulator for partition/timeout/view-change testing and demo CLI mode.

## Local Reproduction & CI

```sh
python3 -m pip install -e . 'mcp==2.3.0' pytest ruff
ruff check .
GEODE_DIAGNOSTICS_INSTALLED="$(command -v geode-diagnostics-mcp)" \
  GEODE_DIAG_LEAN_BIN="$PWD/lean/.lake/build/bin/geode_diag_lean" \
  python3 -m pytest -q tests
geode-diagnostics-mcp check-redundancy demo /partData
geode-diagnostics-mcp compare-parity \
  --lean-bin lean/.lake/build/bin/geode_diag_lean \
  tests/fixtures/parity/partition-partial-deficit.json
```

All 72 tests in `tests/` (verifier truth table, real Geode `1.14.4` capture parsing, mock HTTP Jolokia failures, installed `geode-diagnostics-mcp` stdio protocol & noisy-child stdout isolation, Python/Lean byte-for-byte parity including empty-partition-plus-timeout regression, and recomputed-SHA-256 sabotage detection) run deterministically offline and are configured in [CI](.github/workflows/ci.yml) on `push` to `main`, `pull_request`, and `workflow_dispatch`.

## Scope & Trust Boundaries

- Membership view freshness (`membership_changed`) compares pre-collection and post-collection `list members` snapshots rather than holding an atomic cluster-wide membership lock across member queries.
- Offline test coverage uses captured Apache Geode `1.14.4` `gfsh` outputs and mocked Jolokia HTTP endpoints rather than a continuously running Geode cluster in GitHub Actions.
- An empty partition region (`bucket_count = 0`) does not treat `actual_redundancy = 0` as a bucket deficit unless `num_buckets_without_redundancy > 0`, `configured_redundancy` mismatches registry expectations, or a valid host confirms `region_missing_on_host`. When another expected hosting member is missing or times out on an empty partition region, coverage drops (`PARTIAL`, `UNKNOWN_PARTIAL_COVERAGE`, zero witnesses) rather than fabricating a deficit.

## Contributing & Security

Found an Apache Geode output edge case, false-healthy aggregation scenario, or adapter bug? See [CONTRIBUTING.md](CONTRIBUTING.md) for adding parity/capture tests and [SECURITY.md](SECURITY.md) for security reporting.

## Related Verified Systems

- [`pg-mcp-governance-guard`](https://github.com/gouthamaenugu/pg-mcp-governance-guard) — Lean 4 verified PostgreSQL 18 SQL capability & governance guard MCP server
- [`pg-failover-verify`](https://github.com/gouthamaenugu/pg-failover-verify) — Lean 4 verified PG18/Kafka failover CDC reconciler
- [`pg-valkey-invalidation`](https://github.com/gouthamaenugu/pg-valkey-invalidation) — Lean 4 verified fenced version-floor cache invalidation protocol & PG18/Redis race reproducer

## License

Licensed under the [Apache License, Version 2.0](LICENSE).

<!-- mcp-name: io.github.gouthamaenugu/geode-diagnostics-mcp -->
