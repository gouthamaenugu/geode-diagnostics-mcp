/-
  GeodeDiagnostics.NegativeFixtures
  Machine-checked negative-control fixtures and wrong-verdict rejection theorems
  covering PLAN-M1 Section 1.1 & 1.2 edge cases in pure core Lean 4 (zero sorry).
-/
import GeodeDiagnostics.Spec
import GeodeDiagnostics.Proofs

namespace GeodeDiagnostics

section NegativeControls

/-- 1. Partial timeout on 3-member PARTITION (`server3` times out; `server1`, `server2` healthy):
    MUST yield `PARTIAL` + `UNKNOWN_PARTIAL_COVERAGE` (`2/3 -> 6666 bps -> "0.6666"`),
    NEVER `HEALTHY` or `DEGRADED`. -/
def partialTimeoutFixture : DiagRequest := threeMemberTimeoutCounterexample

theorem partial_timeout_unknown_not_healthy :
    let res := evaluate partialTimeoutFixture
    res.collectionStatus = .PARTIAL ∧
    res.verdict = .UNKNOWN_PARTIAL_COVERAGE ∧
    res.verdict ≠ .HEALTHY ∧
    res.verdict ≠ .DEGRADED ∧
    res.respondedMembers = ["server1", "server2"] ∧
    res.missingMembers = ["server3"] ∧
    res.coverageResponded = 2 ∧
    res.coverageExpected = 3 ∧
    res.coverageBps = 6666 ∧
    res.coverageRatioText = "0.6666" := by
  refine ⟨rfl, rfl, (fun h => by cases h), (fun h => by cases h),
    rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- 2. Aggregate-only evidence without member attribution (`DistributedRegionMXBean` only):
    MUST yield ZERO attributable host coverage, `ERROR` + `UNKNOWN_PARTIAL_COVERAGE`,
    all 3 metrics `.unavailable "no_valid_member_samples"`, NEVER `HEALTHY`. -/
def aggregateOnlyFixture : DiagRequest :=
  { sampleTime := "2026-12-06T00:00:00Z"
    clusterAlias := "prod-geode"
    regionPath := "/partData"
    evidenceSource := "jolokia_aggregate_fallback"
    registry := {
      allowlisted := true
      regionType := .PARTITION
      expectedConfiguredRedundancy := some 1
      expectedHostingMembers := ["server1", "server2"]
      expectedAccessorMembers := []
    }
    membershipChanged := false
    observations := {
      missingOrError := [
        { memberId := none
          reason := "aggregate_only_no_member_attribution"
          detail := some "DistributedRegionMXBean omits member attribution" }
      ]
    } }

theorem aggregate_only_zero_coverage_unknown :
    let res := evaluate aggregateOnlyFixture
    res.collectionStatus = .ERROR ∧
    res.verdict = .UNKNOWN_PARTIAL_COVERAGE ∧
    res.verdict ≠ .HEALTHY ∧
    res.verdict ≠ .DEGRADED ∧
    res.validResponses = [] ∧
    res.respondedMembers = [] ∧
    res.missingMembers = ["server1", "server2"] ∧
    res.coverageResponded = 0 ∧
    res.coverageExpected = 2 ∧
    res.coverageBps = 0 ∧
    res.configuredRedundancy = .unavailable "no_valid_member_samples" ∧
    res.observedLowRedundancyBuckets = .unavailable "no_valid_member_samples" ∧
    res.observedActualRedundancy = .unavailable "no_valid_member_samples" := by
  refine ⟨rfl, rfl, (fun h => by cases h), (fun h => by cases h),
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- 3a. Accessor impersonation (known accessor `acc1` emits numeric partition metrics while
    expected data-store `host1` times out): `acc1` MUST NOT count toward host coverage or
    emit false deficit; logged in `accessorMembersObserved`, yielding `ERROR` + `UNKNOWN_PARTIAL_COVERAGE`. -/
def accessorImpersonationFixture : DiagRequest :=
  { sampleTime := "2026-12-06T00:00:00Z"
    clusterAlias := "prod-geode"
    regionPath := "/partAcc"
    evidenceSource := "gfsh_read_only"
    registry := {
      allowlisted := true
      regionType := .PARTITION
      expectedConfiguredRedundancy := some 1
      expectedHostingMembers := ["host1"]
      expectedAccessorMembers := ["acc1"]
    }
    membershipChanged := false
    observations := {
      validPartition := [
        { memberId := "acc1"
          configuredRedundancy := some 1
          actualRedundancy := some 0
          numBucketsWithoutRedundancy := some 0
          bucketCount := some 0
          localMaxMemory := some 0 }
      ]
      missingOrError := [
        { memberId := some "host1", reason := "timeout", detail := some "member_unreachable" }
      ]
    } }

theorem accessor_impersonation_rejected :
    let res := evaluate accessorImpersonationFixture
    res.collectionStatus = .ERROR ∧
    res.verdict = .UNKNOWN_PARTIAL_COVERAGE ∧
    res.verdict ≠ .HEALTHY ∧
    res.verdict ≠ .DEGRADED ∧
    res.validResponses = [] ∧
    res.respondedMembers = [] ∧
    res.missingMembers = ["host1"] ∧
    res.accessorMembersObserved = ["acc1"] ∧
    res.coverageResponded = 0 ∧
    res.coverageExpected = 1 := by
  refine ⟨rfl, rfl, (fun h => by cases h), (fun h => by cases h),
    rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- 3b. Expected host reporting `local_max_memory = 0` (`accessor_only_without_storage`):
    MUST be excluded from `validResponses` and moved to `missingMembers`, NEVER `HEALTHY`. -/
def hostWithoutStorageFixture : DiagRequest :=
  { sampleTime := "2026-12-06T00:00:00Z"
    clusterAlias := "prod-geode"
    regionPath := "/partData"
    evidenceSource := "gfsh_read_only"
    registry := {
      allowlisted := true
      regionType := .PARTITION
      expectedConfiguredRedundancy := some 1
      expectedHostingMembers := ["host1"]
      expectedAccessorMembers := []
    }
    membershipChanged := false
    observations := {
      validPartition := [
        { memberId := "host1"
          configuredRedundancy := some 1
          actualRedundancy := some 1
          numBucketsWithoutRedundancy := some 0
          bucketCount := some 0
          localMaxMemory := some 0 }
      ]
    } }

theorem host_without_storage_not_healthy :
    let res := evaluate hostWithoutStorageFixture
    res.collectionStatus = .ERROR ∧
    res.verdict = .UNKNOWN_PARTIAL_COVERAGE ∧
    res.verdict ≠ .HEALTHY ∧
    res.respondedMembers = [] ∧
    res.missingMembers = ["host1"] ∧
    res.perMemberErrors = [("host1", "accessor_only_without_storage")] := by
  refine ⟨rfl, rfl, (fun h => by cases h), rfl, rfl, rfl⟩

/-- 4. REPLICATE region timeout (`server1`, `server2` unreachable, zero valid responses):
    MUST yield `ERROR` + `UNKNOWN_PARTIAL_COVERAGE`, `hasDeficit = false`, and
    all 3 metrics `.notApplicable "replicated_region"`. -/
def replicateTimeoutFixture : DiagRequest :=
  { sampleTime := "2026-12-06T00:00:00Z"
    clusterAlias := "prod-geode"
    regionPath := "/repData"
    evidenceSource := "gfsh_read_only"
    registry := {
      allowlisted := true
      regionType := .REPLICATE
      expectedConfiguredRedundancy := none
      expectedHostingMembers := ["server1", "server2"]
      expectedAccessorMembers := []
    }
    membershipChanged := false
    observations := {
      missingOrError := [
        { memberId := some "server1", reason := "timeout" },
        { memberId := some "server2", reason := "rpc_error", detail := some "connection refused" }
      ]
    } }

theorem replicate_timeout_unknown_and_not_applicable :
    let res := evaluate replicateTimeoutFixture
    res.collectionStatus = .ERROR ∧
    res.verdict = .UNKNOWN_PARTIAL_COVERAGE ∧
    res.verdict ≠ .HEALTHY ∧
    res.verdict ≠ .DEGRADED ∧
    res.hasDeficit = false ∧
    res.validResponses = [] ∧
    res.configuredRedundancy = .notApplicable "replicated_region" ∧
    res.observedLowRedundancyBuckets = .notApplicable "replicated_region" ∧
    res.observedActualRedundancy = .notApplicable "replicated_region" := by
  refine ⟨rfl, rfl, (fun h => by cases h), (fun h => by cases h),
    rfl, rfl, rfl, rfl, rfl⟩

/-- 5. Confirmed replica absence (`REPLICATE` with affirmative `replica_present = false` on `host1`,
    unchanged view): MUST yield `COMPLETE` + `DEGRADED`, `hasDeficit = true`, witness recorded,
    and all 3 metrics `.notApplicable "replicated_region"`. -/
def confirmedReplicaAbsentFixture : DiagRequest :=
  { sampleTime := "2026-12-06T00:00:00Z"
    clusterAlias := "prod-geode"
    regionPath := "/repData"
    evidenceSource := "gfsh_read_only"
    registry := {
      allowlisted := true
      regionType := .REPLICATE
      expectedConfiguredRedundancy := none
      expectedHostingMembers := ["host1"]
      expectedAccessorMembers := []
    }
    membershipChanged := false
    observations := {
      validReplicate := [
        { memberId := "host1", replicaPresent := some false }
      ]
    } }

theorem confirmed_replica_absence_complete_degraded :
    let res := evaluate confirmedReplicaAbsentFixture
    res.collectionStatus = .COMPLETE ∧
    res.verdict = .DEGRADED ∧
    res.verdict ≠ .HEALTHY ∧
    res.verdict ≠ .UNKNOWN_PARTIAL_COVERAGE ∧
    res.hasDeficit = true ∧
    res.respondedMembers = ["host1"] ∧
    res.missingMembers = [] ∧
    res.witnesses.length = 1 ∧
    res.configuredRedundancy = .notApplicable "replicated_region" ∧
    res.observedLowRedundancyBuckets = .notApplicable "replicated_region" ∧
    res.observedActualRedundancy = .notApplicable "replicated_region" := by
  refine ⟨rfl, rfl, (fun h => by cases h), (fun h => by cases h),
    rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- 6. Confirmed partition deficit + partial timeout (modeled after Geode 1.14.4 `server2` loss):
    `server1` reports `configured=1, actual=0, low=2, bucketCount=4`; `server2` times out.
    MUST yield `PARTIAL` + `DEGRADED` (`1/2 -> 5000 bps -> "0.5000"`), NEVER `HEALTHY` or `UNKNOWN_PARTIAL_COVERAGE`. -/
def partitionDeficitPlusTimeoutFixture : DiagRequest :=
  { sampleTime := "2026-12-06T00:00:00Z"
    clusterAlias := "prod-geode"
    regionPath := "/partData"
    evidenceSource := "gfsh_read_only"
    registry := {
      allowlisted := true
      regionType := .PARTITION
      expectedConfiguredRedundancy := some 1
      expectedHostingMembers := ["server1", "server2"]
      expectedAccessorMembers := []
    }
    membershipChanged := false
    observations := {
      validPartition := [
        { memberId := "server1"
          configuredRedundancy := some 1
          actualRedundancy := some 0
          numBucketsWithoutRedundancy := some 2
          bucketCount := some 4 }
      ]
      missingOrError := [
        { memberId := some "server2", reason := "timeout" }
      ]
    } }

theorem confirmed_partition_deficit_plus_timeout_degraded :
    let res := evaluate partitionDeficitPlusTimeoutFixture
    res.collectionStatus = .PARTIAL ∧
    res.verdict = .DEGRADED ∧
    res.verdict ≠ .HEALTHY ∧
    res.verdict ≠ .UNKNOWN_PARTIAL_COVERAGE ∧
    res.coverageResponded = 1 ∧
    res.coverageExpected = 2 ∧
    res.coverageBps = 5000 ∧
    res.coverageRatioText = "0.5000" ∧
    res.configuredRedundancy = .observed 1 ∧
    res.observedLowRedundancyBuckets = .observed 2 ∧
    res.observedActualRedundancy = .observed 0 ∧
    res.witnesses.length = 1 := by
  refine ⟨rfl, rfl, (fun h => by cases h), (fun h => by cases h),
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- 7. Membership view change (`membershipChanged = true`) even with 100% responding healthy hosts:
    MUST yield `VIEW_CHANGED` + `UNKNOWN_PARTIAL_COVERAGE`, NEVER `HEALTHY`. -/
def viewChangedHealthyRespondersFixture : DiagRequest :=
  { sampleTime := "2026-12-06T00:00:00Z"
    clusterAlias := "prod-geode"
    regionPath := "/partData"
    evidenceSource := "gfsh_read_only"
    registry := {
      allowlisted := true
      regionType := .PARTITION
      expectedConfiguredRedundancy := some 1
      expectedHostingMembers := ["server1", "server2"]
      expectedAccessorMembers := []
    }
    membershipChanged := true
    observations := {
      validPartition := [
        { memberId := "server1"
          configuredRedundancy := some 1
          actualRedundancy := some 1
          numBucketsWithoutRedundancy := some 0
          bucketCount := some 4 },
        { memberId := "server2"
          configuredRedundancy := some 1
          actualRedundancy := some 1
          numBucketsWithoutRedundancy := some 0
          bucketCount := some 4 }
      ]
    } }

theorem view_changed_never_healthy :
    let res := evaluate viewChangedHealthyRespondersFixture
    res.collectionStatus = .VIEW_CHANGED ∧
    res.verdict = .UNKNOWN_PARTIAL_COVERAGE ∧
    res.verdict ≠ .HEALTHY := by
  refine ⟨rfl, rfl, (fun h => by cases h)⟩

/-- 8. Invalid registry (`REPLICATE` given partition redundancy or unallowlisted cluster):
    MUST yield `ERROR` + `INVALID_REQUEST` (`exitCode = 3`), NEVER `HEALTHY`. -/
def invalidRegistryFixture : DiagRequest :=
  { sampleTime := "2026-12-06T00:00:00Z"
    clusterAlias := "prod-geode"
    regionPath := "/repData"
    evidenceSource := "gfsh_read_only"
    registry := {
      allowlisted := true
      regionType := .REPLICATE
      expectedConfiguredRedundancy := some 1
      expectedHostingMembers := ["server1"]
      expectedAccessorMembers := []
    }
    membershipChanged := false
    observations := {
      validReplicate := [{ memberId := "server1", replicaPresent := some true }]
    } }

theorem invalid_registry_rejected :
    let res := evaluate invalidRegistryFixture
    res.collectionStatus = .ERROR ∧
    res.verdict = .INVALID_REQUEST ∧
    res.verdict ≠ .HEALTHY ∧
    res.exitCode = 3 := by
  refine ⟨rfl, rfl, (fun h => by cases h), rfl⟩

/-- 9. Empty partition fixture (`bucketCount = 0`, `actualRedundancy = 0`, `configuredRedundancy = 1`,
    `numBucketsWithoutRedundancy = 0`) does NOT trigger a false `actual < configured` deficit. -/
def emptyPartitionFixture : DiagRequest :=
  { sampleTime := "2026-12-06T00:00:00Z"
    clusterAlias := "prod-geode"
    regionPath := "/emptyPart"
    evidenceSource := "gfsh_read_only"
    registry := {
      allowlisted := true
      regionType := .PARTITION
      expectedConfiguredRedundancy := some 1
      expectedHostingMembers := ["host1"]
      expectedAccessorMembers := []
    }
    membershipChanged := false
    observations := {
      validPartition := [
        { memberId := "host1"
          configuredRedundancy := some 1
          actualRedundancy := some 0
          numBucketsWithoutRedundancy := some 0
          bucketCount := some 0 }
      ]
    } }

theorem empty_partition_no_false_deficit :
    let res := evaluate emptyPartitionFixture
    res.collectionStatus = .COMPLETE ∧
    res.verdict = .HEALTHY ∧
    res.hasDeficit = false ∧
    res.witnesses = [] ∧
    res.observedActualRedundancy = .observed 0 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- 10. All 13 mutating GFSH verbs and dangerous MCP tool names are rejected. -/
theorem negative_mutating_commands_rejected :
    parseReadOnlyGfsh "create region --name=/r --type=PARTITION" = none ∧
    parseReadOnlyGfsh "destroy region --name=/r" = none ∧
    parseReadOnlyGfsh "alter region --name=/r --eviction-max-memory=100" = none ∧
    parseReadOnlyGfsh "rebalance --include-region=/r" = none ∧
    parseReadOnlyGfsh "put --region=/r --key=k --value=v" = none ∧
    parseReadOnlyGfsh "remove --region=/r --key=k" = none ∧
    parseReadOnlyGfsh "clear --region=/r" = none ∧
    parseReadOnlyGfsh "stop server --name=s1" = none ∧
    parseReadOnlyGfsh "shutdown --include-locators=true" = none ∧
    parseReadOnlyGfsh "deploy --jar=/tmp/a.jar" = none ∧
    parseReadOnlyGfsh "undeploy --jar=a.jar" = none ∧
    parseReadOnlyGfsh "import data --region=/r --file=/tmp/x.gfd" = none ∧
    parseReadOnlyGfsh "export data --region=/r --file=/tmp/x.gfd" = none ∧
    resolveMcpTool "destroy_region" = none := by
  decide

end NegativeControls

end GeodeDiagnostics
