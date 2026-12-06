/-
  GeodeDiagnostics.AxiomCheck
  Prints `#print axioms` for every PLAN-M1 Section 1.2 theorem and negative-control
  theorem, and programmatically fails elaboration (exit ≠ 0) if any required theorem
  is missing, or if any constant under `GeodeDiagnostics` or any transitive dependency
  of a required theorem uses an axiom outside `{propext, Quot.sound, Classical.choice}`
  (including `sorryAx`).
-/
import Lean
import GeodeDiagnostics.Sha256
import GeodeDiagnostics.Spec
import GeodeDiagnostics.Proofs
import GeodeDiagnostics.NegativeFixtures

open GeodeDiagnostics

#print axioms partial_or_view_changed_never_healthy
#print axioms no_valid_responses_unknown
#print axioms deficit_preserved_under_partial_coverage
#print axioms confirmed_complete_deficit_degraded
#print axioms replicate_all_metrics_not_applicable
#print axioms partition_no_sample_unavailable
#print axioms adding_partition_deficit_forces_degraded
#print axioms same_view_removing_response_never_healthy
#print axioms same_view_degradation_dominance
#print axioms read_only_tool_capability_isolation
#print axioms mutating_gfsh_rejected
#print axioms naive_responded_only_counterexample

#print axioms partial_timeout_unknown_not_healthy
#print axioms aggregate_only_zero_coverage_unknown
#print axioms accessor_impersonation_rejected
#print axioms host_without_storage_not_healthy
#print axioms replicate_timeout_unknown_and_not_applicable
#print axioms confirmed_replica_absence_complete_degraded
#print axioms confirmed_partition_deficit_plus_timeout_degraded
#print axioms view_changed_never_healthy
#print axioms invalid_registry_rejected
#print axioms empty_partition_no_false_deficit
#print axioms negative_mutating_commands_rejected

namespace GeodeDiagnosticsAudit

open Lean Lean.Elab.Command

private partial def collectTransitiveDeps (env : Environment) (roots : List Name) : NameSet :=
  let rec go (queue : List Name) (visited : NameSet) : NameSet :=
    match queue with
    | [] => visited
    | n :: rest =>
      if visited.contains n then
        go rest visited
      else
        let visited' := visited.insert n
        match env.find? n with
        | none => go rest visited'
        | some info =>
          let fromType := info.type.getUsedConstants.toList
          let fromVal := match info.value? (allowOpaque := true) with
            | some e => e.getUsedConstants.toList
            | none => []
          go (fromType ++ fromVal ++ rest) visited'
  go roots {}

def requiredTheorems : List Name := [
  ``GeodeDiagnostics.partial_or_view_changed_never_healthy,
  ``GeodeDiagnostics.no_valid_responses_unknown,
  ``GeodeDiagnostics.deficit_preserved_under_partial_coverage,
  ``GeodeDiagnostics.confirmed_complete_deficit_degraded,
  ``GeodeDiagnostics.replicate_all_metrics_not_applicable,
  ``GeodeDiagnostics.partition_no_sample_unavailable,
  ``GeodeDiagnostics.adding_partition_deficit_forces_degraded,
  ``GeodeDiagnostics.same_view_removing_response_never_healthy,
  ``GeodeDiagnostics.same_view_degradation_dominance,
  ``GeodeDiagnostics.read_only_tool_capability_isolation,
  ``GeodeDiagnostics.mutating_gfsh_rejected,
  ``GeodeDiagnostics.naive_responded_only_counterexample,
  ``GeodeDiagnostics.partial_timeout_unknown_not_healthy,
  ``GeodeDiagnostics.aggregate_only_zero_coverage_unknown,
  ``GeodeDiagnostics.accessor_impersonation_rejected,
  ``GeodeDiagnostics.host_without_storage_not_healthy,
  ``GeodeDiagnostics.replicate_timeout_unknown_and_not_applicable,
  ``GeodeDiagnostics.confirmed_replica_absence_complete_degraded,
  ``GeodeDiagnostics.confirmed_partition_deficit_plus_timeout_degraded,
  ``GeodeDiagnostics.view_changed_never_healthy,
  ``GeodeDiagnostics.invalid_registry_rejected,
  ``GeodeDiagnostics.empty_partition_no_false_deficit,
  ``GeodeDiagnostics.negative_mutating_commands_rejected
]

def runAxiomAudit (required : List Name) : CommandElabM Unit := do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Quot.sound, ``Classical.choice]
  for thm in required do
    if !env.contains thm then
      throwError "missing required theorem: {thm}"
    let thmAxioms ← liftCoreM (collectAxioms thm)
    for ax in thmAxioms do
      if !(allowed.contains ax) then
        throwError "unapproved axiom {ax} used by required theorem {thm}"
  let transitive := collectTransitiveDeps env required
  let mut transitiveCount := 0
  for dep in transitive.toList do
    if let some info := env.find? dep then
      if let .axiomInfo _ := info then
        if !(allowed.contains dep) then
          throwError "unapproved transitive axiom declaration {dep} reachable from required theorems"
    let depAxioms ← liftCoreM (collectAxioms dep)
    for ax in depAxioms do
      if !(allowed.contains ax) then
        throwError "unapproved axiom {ax} in transitive dependency {dep}"
    transitiveCount := transitiveCount + 1
  let mut checkedCount := 0
  for (n, info) in env.constants.toList do
    if n.toString.contains "GeodeDiagnostics" && !n.toString.contains "GeodeDiagnosticsAudit" then
      if let .axiomInfo _ := info then
        if !(allowed.contains n) then
          throwError "unapproved axiom declaration under GeodeDiagnostics: {n}"
      let axioms ← liftCoreM (collectAxioms n)
      for ax in axioms do
        if !(allowed.contains ax) then
          throwError "unapproved axiom {ax} used by {n}"
      checkedCount := checkedCount + 1
  IO.println s!"AxiomCheck OK: audited {checkedCount} GeodeDiagnostics constants, {transitiveCount} transitive dependencies, {required.length} required theorems; axioms subset of [propext, Quot.sound, Classical.choice], 0 sorry."

end GeodeDiagnosticsAudit

section AutomatedAudit

#eval GeodeDiagnosticsAudit.runAxiomAudit GeodeDiagnosticsAudit.requiredTheorems

end AutomatedAudit
