/-
  GeodeDiagnostics.Proofs
  Machine-checked proofs of all 8 required PLAN-M1 Section 1.2 theorems
  (plus read-only / GFSH isolation and constructive 3-member counterexample)
  in pure core Lean 4 (zero external dependencies, zero sorry).
-/
import GeodeDiagnostics.Spec

namespace GeodeDiagnostics

/-! ## Helper Lemmas over List, Sorting & Host Classification -/

section Helpers

private theorem insertUniqueStr_mem {x a : String} {xs : List String} :
    x ∈ insertUniqueStr a xs ↔ x = a ∨ x ∈ xs := by
  induction xs with
  | nil =>
    simp [insertUniqueStr]
  | cons y ys ih =>
    simp only [insertUniqueStr]
    split
    · rename_i hEq
      have ha : a = y := eq_of_beq hEq
      subst ha
      constructor
      · intro h; exact Or.inr h
      · intro h
        cases h with
        | inl hx => subst hx; exact List.Mem.head _
        | inr hy => exact hy
    · split
      · simp [List.mem_cons]
      · simp only [List.mem_cons, ih]
        constructor
        · rintro (rfl | rfl | h)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr h)
        · rintro (rfl | rfl | h)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr h)

theorem mem_sortUniqueStrs {x : String} {xs : List String} :
    x ∈ sortUniqueStrs xs ↔ x ∈ xs := by
  induction xs with
  | nil => simp [sortUniqueStrs]
  | cons a as ih =>
    simp only [sortUniqueStrs, insertUniqueStr_mem, ih, List.mem_cons]

theorem sortUniqueStrs_nonempty_of_nonempty {xs : List String} (hne : xs ≠ []) :
    sortUniqueStrs xs ≠ [] := by
  cases xs with
  | nil => contradiction
  | cons a as =>
    intro h
    have hmem : a ∈ sortUniqueStrs (a :: as) := mem_sortUniqueStrs.mpr (List.Mem.head _)
    rw [h] at hmem
    cases hmem

theorem dedupEq_ne_nil {α : Type} [BEq α] {xs : List α} (hne : xs ≠ []) :
    dedupEq xs ≠ [] := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    simp only [dedupEq]
    cases xs with
    | nil => simp [dedupEq]
    | cons y ys =>
      have hSub : dedupEq (y :: ys) ≠ [] := ih (by simp)
      split
      · exact hSub
      · simp

private theorem validRequest_hosts_nonempty {req : DiagRequest}
    (hValid : isValidRequest req = true) :
    req.registry.expectedHostingMembers ≠ [] := by
  simp only [isValidRequest, isValidRegistry, Bool.and_eq_true] at hValid
  intro hEmpty
  simp [hEmpty] at hValid

private theorem classifyExpectedHosts_mem_expected (req : DiagRequest) :
    let expected := sortUniqueStrs req.registry.expectedHostingMembers
    ∀ m, m ∈ expected →
      (∃ obs ∈ (classifyExpectedHosts req).1, obs.memberId = m) ∨
      m ∈ (classifyExpectedHosts req).2.1 := by
  intro expected m hm
  simp only [classifyExpectedHosts]
  have hcm : classifyMember req m ∈ expected.map (classifyMember req) :=
    List.mem_map_of_mem hm
  cases hcls : classifyMember req m with
  | valid obs =>
    have hobsMem : obs ∈ (expected.map (classifyMember req)).filterMap (fun
        | .valid o => some o
        | .missing _ _ => none) := by
      rw [List.mem_filterMap]
      refine ⟨classifyMember req m, hcm, ?_⟩
      rw [hcls]
    have hId : obs.memberId = m := by
      simp only [classifyMember] at hcls
      split at hcls
      · cases hcls
      · split at hcls
        · cases hcls
        · cases hcls; rfl
        · cases hcls
    exact Or.inl ⟨obs, hobsMem, hId⟩
  | missing m' err =>
    have hmEq : m' = m := by
      simp only [classifyMember] at hcls
      split at hcls
      · cases hcls; rfl
      · split at hcls
        · cases hcls; rfl
        · cases hcls
        · cases hcls; rfl
    subst hmEq
    have hmiss : m' ∈ (expected.map (classifyMember req)).filterMap (fun
        | .valid _ => none
        | .missing m0 _ => some m0) := by
      rw [List.mem_filterMap]
      refine ⟨classifyMember req m', hcm, ?_⟩
      rw [hcls]
    exact Or.inr hmiss

private theorem classifyExpectedHosts_valid_mem_expected (req : DiagRequest) :
    ∀ obs ∈ (classifyExpectedHosts req).1,
      obs.memberId ∈ sortUniqueStrs req.registry.expectedHostingMembers := by
  intro obs hobs
  simp only [classifyExpectedHosts, List.mem_filterMap] at hobs
  rcases hobs with ⟨cls, hclsMem, hclsEq⟩
  rw [List.mem_map] at hclsMem
  rcases hclsMem with ⟨m, hmExp, hmCls⟩
  rw [← hmCls] at hclsEq
  cases hcm : classifyMember req m with
  | valid o =>
    rw [hcm] at hclsEq
    simp only [Option.some.injEq] at hclsEq
    subst hclsEq
    have hId : o.memberId = m := by
      simp only [classifyMember] at hcm
      split at hcm
      · cases hcm
      · split at hcm
        · cases hcm
        · cases hcm; rfl
        · cases hcm
    rw [hId]
    exact hmExp
  | missing _ _ =>
    rw [hcm] at hclsEq
    cases hclsEq

private theorem classifyExpectedHosts_missing_iff (req : DiagRequest) (m : String) :
    m ∈ (classifyExpectedHosts req).2.1 ↔
      m ∈ sortUniqueStrs req.registry.expectedHostingMembers ∧
      (∀ obs ∈ (classifyExpectedHosts req).1, obs.memberId ≠ m) := by
  constructor
  · intro hm
    simp only [classifyExpectedHosts, List.mem_filterMap] at hm
    rcases hm with ⟨cls, hclsMem, hclsEq⟩
    rw [List.mem_map] at hclsMem
    rcases hclsMem with ⟨m0, hm0Exp, hm0Cls⟩
    rw [← hm0Cls] at hclsEq
    cases hcm0 : classifyMember req m0 with
    | valid _ =>
      rw [hcm0] at hclsEq; cases hclsEq
    | missing m1 err =>
      rw [hcm0] at hclsEq
      simp only [Option.some.injEq] at hclsEq
      have hm10 : m1 = m0 := by
        simp only [classifyMember] at hcm0
        split at hcm0
        · cases hcm0; rfl
        · split at hcm0
          · cases hcm0; rfl
          · cases hcm0
          · cases hcm0; rfl
      subst hclsEq
      rw [hm10]
      refine ⟨hm0Exp, ?_⟩
      intro obs hobs hobsId
      simp only [classifyExpectedHosts, List.mem_filterMap] at hobs
      rcases hobs with ⟨cls2, hcls2Mem, hcls2Eq⟩
      rw [List.mem_map] at hcls2Mem
      rcases hcls2Mem with ⟨m2, _, hm2Cls⟩
      rw [← hm2Cls] at hcls2Eq
      cases hcm2 : classifyMember req m2 with
      | missing _ _ =>
        rw [hcm2] at hcls2Eq; cases hcls2Eq
      | valid o2 =>
        rw [hcm2] at hcls2Eq
        simp only [Option.some.injEq] at hcls2Eq
        subst hcls2Eq
        have ho2Id : o2.memberId = m2 := by
          simp only [classifyMember] at hcm2
          split at hcm2
          · cases hcm2
          · split at hcm2
            · cases hcm2
            · cases hcm2; rfl
            · cases hcm2
        rw [ho2Id] at hobsId
        subst hobsId
        rw [hcm0] at hcm2
        cases hcm2
  · rintro ⟨hmExp, hnoValid⟩
    cases classifyExpectedHosts_mem_expected req m hmExp with
    | inl h =>
      rcases h with ⟨obs, hobs, hId⟩
      exact absurd hId (hnoValid obs hobs)
    | inr hmiss => exact hmiss

theorem mem_respondedMembers_iff (req : DiagRequest) (hValid : isValidRequest req = true) (m : String) :
    m ∈ (evaluate req).respondedMembers ↔
      ∃ obs ∈ (evaluate req).validResponses, obs.memberId = m := by
  simp only [evaluate, hValid, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    List.mem_map]

theorem mem_respondedMembers_mem_expected (req : DiagRequest) (hValid : isValidRequest req = true) (m : String) :
    m ∈ (evaluate req).respondedMembers → m ∈ (evaluate req).expectedMembers := by
  intro hm
  rw [mem_respondedMembers_iff req hValid] at hm
  rcases hm with ⟨obs, hobs, hId⟩
  simp only [evaluate, hValid, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hobs ⊢
  rw [← hId]
  exact classifyExpectedHosts_valid_mem_expected req obs hobs

theorem mem_missingMembers_iff (req : DiagRequest) (hValid : isValidRequest req = true) (m : String) :
    m ∈ (evaluate req).missingMembers ↔
      m ∈ (evaluate req).expectedMembers ∧ m ∉ (evaluate req).respondedMembers := by
  simp only [evaluate, hValid, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    classifyExpectedHosts_missing_iff, List.mem_map, not_exists, not_and]

private theorem hasDeficit_true_implies_validResponses_nonempty (req : DiagRequest)
    (hValid : isValidRequest req = true)
    (hDef : (evaluate req).hasDeficit = true) :
    (evaluate req).validResponses ≠ [] := by
  simp only [evaluate, hValid, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hDef ⊢
  intro hEmpty
  rw [hEmpty] at hDef
  simp at hDef

private theorem splitWsLowerChars_prepend (pre suf acc : List Char)
    (hNoWs : ∀ c ∈ pre, isWsChar c = false) :
    splitWsLowerChars (pre ++ suf) acc =
      splitWsLowerChars suf (pre.reverse.map asciiLowerChar ++ acc) := by
  induction pre generalizing acc with
  | nil => rfl
  | cons x xs ih =>
    have hx : isWsChar x = false := hNoWs x (List.Mem.head _)
    have hxs : ∀ c ∈ xs, isWsChar c = false := fun c hc => hNoWs c (List.Mem.tail _ hc)
    simp only [List.cons_append, splitWsLowerChars, hx, Bool.false_eq_true, ↓reduceIte]
    rw [ih (asciiLowerChar x :: acc) hxs]
    simp [List.reverse_cons, List.map_append, List.append_assoc]

private theorem splitWsLowerChars_word_mem (pre suf : List Char)
    (hne : pre ≠ [])
    (hNoWs : ∀ c ∈ pre, isWsChar c = false)
    (hSuf : suf = [] ∨ ∃ c cs, suf = c :: cs ∧ isWsChar c = true) :
    String.ofList (pre.map asciiLowerChar) ∈ splitWsLowerChars (pre ++ suf) [] := by
  rw [splitWsLowerChars_prepend pre suf [] hNoWs]
  simp only [List.append_nil]
  have hRevNe : pre.reverse.map asciiLowerChar ≠ [] := by
    intro hEmpty
    have : pre.reverse = [] := by
      cases hpr : pre.reverse with
      | nil => rfl
      | cons _ _ => rw [hpr] at hEmpty; cases hEmpty
    exact hne (List.reverse_eq_nil_iff.mp this)
  cases hAcc : pre.reverse.map asciiLowerChar with
  | nil => exact absurd hAcc hRevNe
  | cons h t =>
    have hEqRev : (h :: t).reverse = pre.map asciiLowerChar := by
      rw [← hAcc, ← List.map_reverse, List.reverse_reverse]
    cases hSuf with
    | inl hNil =>
      subst hNil
      simp only [splitWsLowerChars, hEqRev]
      exact List.Mem.head _
    | inr hCons =>
      rcases hCons with ⟨c, cs, hEqSuf, hcWs⟩
      subst hEqSuf
      simp only [splitWsLowerChars, hcWs, ↓reduceIte, hEqRev]
      exact List.Mem.head _

end Helpers

/-! ## Required Formal Theorems (PLAN-M1 Section 1.2) -/

/-- Theorem 1: Any non-`COMPLETE` collection status (`PARTIAL`, `VIEW_CHANGED`, or `ERROR`)
    can NEVER yield `verdict = .HEALTHY`. -/
theorem partial_or_view_changed_never_healthy (req : DiagRequest)
    (hNotComplete : (evaluate req).collectionStatus ≠ .COMPLETE) :
    (evaluate req).verdict ≠ .HEALTHY := by
  unfold evaluate at hNotComplete ⊢
  by_cases hVal : isValidRequest req = true
  · simp only [hVal, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hNotComplete ⊢
    by_cases hDef : ((classifyExpectedHosts req).1.any
        (obsHasDeficit req.registry.expectedConfiguredRedundancy)) = true
    · simp only [hDef, ↓reduceIte]
      intro h; cases h
    · have hDefF : ((classifyExpectedHosts req).1.any
          (obsHasDeficit req.registry.expectedConfiguredRedundancy)) = false :=
        Bool.eq_false_iff.mpr hDef
      simp only [hDefF, Bool.false_eq_true, ↓reduceIte]
      have hVC : (CollectionStatus.VIEW_CHANGED != CollectionStatus.COMPLETE) = true := rfl
      have hEC : (CollectionStatus.ERROR != CollectionStatus.COMPLETE) = true := rfl
      have hPC : (CollectionStatus.PARTIAL != CollectionStatus.COMPLETE) = true := rfl
      by_cases hmc : req.membershipChanged = true
      · simp only [hmc, ↓reduceIte, hVC]; intro h; cases h
      · have hmcF : req.membershipChanged = false := Bool.eq_false_iff.mpr hmc
        simp only [hmcF, Bool.false_eq_true, ↓reduceIte] at hNotComplete ⊢
        by_cases hE : (classifyExpectedHosts req).1.isEmpty = true
        · simp only [hE, ↓reduceIte, hEC]; intro h; cases h
        · have hEF : (classifyExpectedHosts req).1.isEmpty = false := Bool.eq_false_iff.mpr hE
          simp only [hEF, Bool.false_eq_true, ↓reduceIte] at hNotComplete ⊢
          by_cases hM : (classifyExpectedHosts req).2.1.isEmpty = true
          · simp only [hM, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hNotComplete
            exact absurd rfl hNotComplete
          · have hMF : (classifyExpectedHosts req).2.1.isEmpty = false := Bool.eq_false_iff.mpr hM
            simp only [hMF, Bool.not_false, ↓reduceIte, hPC]; intro h; cases h
  · have hValF : isValidRequest req = false := Bool.eq_false_iff.mpr hVal
    simp only [hValF, Bool.not_false, ↓reduceIte]
    intro h; cases h

/-- Theorem 2: Under any valid request with zero valid host responses,
    `hasDeficit = false`, `verdict = .UNKNOWN_PARTIAL_COVERAGE`, and
    `collectionStatus` is either `.ERROR` or `.VIEW_CHANGED`. -/
theorem no_valid_responses_unknown (req : DiagRequest)
    (hValid : isValidRequest req = true)
    (hEmpty : (evaluate req).validResponses = []) :
    (evaluate req).hasDeficit = false ∧
    (evaluate req).verdict = .UNKNOWN_PARTIAL_COVERAGE ∧
    ((evaluate req).collectionStatus = .ERROR ∨ (evaluate req).collectionStatus = .VIEW_CHANGED) := by
  simp only [evaluate, hValid, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hEmpty ⊢
  rw [hEmpty]
  simp only [List.any_nil, List.isEmpty_nil, ↓reduceIte]
  have hVC : (CollectionStatus.VIEW_CHANGED != CollectionStatus.COMPLETE) = true := rfl
  have hEC : (CollectionStatus.ERROR != CollectionStatus.COMPLETE) = true := rfl
  by_cases hmc : req.membershipChanged = true
  · simp [hmc, hVC]
  · have hmcF : req.membershipChanged = false := Bool.eq_false_iff.mpr hmc
    simp [hmcF, hEC]

/-- Theorem 3: A confirmed deficit observed on at least one valid host response is preserved
    even when other hosts are missing (`missingMembers ≠ []`): `verdict = .DEGRADED` and
    `collectionStatus` is `.PARTIAL` or `.VIEW_CHANGED` (never `.COMPLETE` or `.ERROR`). -/
theorem deficit_preserved_under_partial_coverage (req : DiagRequest)
    (hValid : isValidRequest req = true)
    (hDef : (evaluate req).hasDeficit = true)
    (hMiss : (evaluate req).missingMembers ≠ []) :
    (evaluate req).verdict = .DEGRADED ∧
    ((evaluate req).collectionStatus = .PARTIAL ∨ (evaluate req).collectionStatus = .VIEW_CHANGED) := by
  have hNonEmpty := hasDeficit_true_implies_validResponses_nonempty req hValid hDef
  simp only [evaluate, hValid, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hDef hMiss hNonEmpty ⊢
  have hNotEmptyBool : (classifyExpectedHosts req).1.isEmpty = false := by
    cases h : (classifyExpectedHosts req).1 with
    | nil => exact absurd h hNonEmpty
    | cons _ _ => rfl
  have hMissNotEmptyBool : (classifyExpectedHosts req).2.1.isEmpty = false := by
    cases h : (classifyExpectedHosts req).2.1 with
    | nil => exact absurd h hMiss
    | cons _ _ => rfl
  simp only [hDef, ↓reduceIte, hNotEmptyBool, hMissNotEmptyBool, Bool.false_eq_true,
    Bool.not_false, true_and]
  by_cases hmc : req.membershipChanged = true
  · simp [hmc]
  · have hmcF : req.membershipChanged = false := Bool.eq_false_iff.mpr hmc
    simp [hmcF]

/-- Theorem 4: Under complete, view-stable coverage (`missingMembers = []` and `¬membershipChanged`),
    a confirmed deficit produces `collectionStatus = .COMPLETE` and `verdict = .DEGRADED`. -/
theorem confirmed_complete_deficit_degraded (req : DiagRequest)
    (hValid : isValidRequest req = true)
    (hDef : (evaluate req).hasDeficit = true)
    (hNoMiss : (evaluate req).missingMembers = [])
    (hSameView : req.membershipChanged = false) :
    (evaluate req).collectionStatus = .COMPLETE ∧
    (evaluate req).verdict = .DEGRADED := by
  have hNonEmpty := hasDeficit_true_implies_validResponses_nonempty req hValid hDef
  simp only [evaluate, hValid, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hNonEmpty hDef hNoMiss
  simp only [evaluate, hValid, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    hSameView, Bool.false_eq_true, hNoMiss]
  have hNotEmptyBool : (classifyExpectedHosts req).1.isEmpty = false := by
    cases h : (classifyExpectedHosts req).1 with
    | nil => exact absurd h hNonEmpty
    | cons _ _ => rfl
  simp [hNotEmptyBool, hDef]

/-- Theorem 5: Every valid `REPLICATE` request marks all three redundancy/bucket metrics as
    `.notApplicable "replicated_region"`. -/
theorem replicate_all_metrics_not_applicable (req : DiagRequest)
    (hValid : isValidRequest req = true)
    (hRep : req.registry.regionType = .REPLICATE) :
    (evaluate req).configuredRedundancy = .notApplicable "replicated_region" ∧
    (evaluate req).observedLowRedundancyBuckets = .notApplicable "replicated_region" ∧
    (evaluate req).observedActualRedundancy = .notApplicable "replicated_region" := by
  simp only [evaluate, hValid, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    computeMetrics, hRep, and_self]

/-- Theorem 6: Every valid `PARTITION` request with zero valid host responses marks all three
    metrics as `.unavailable "no_valid_member_samples"`. -/
theorem partition_no_sample_unavailable (req : DiagRequest)
    (hValid : isValidRequest req = true)
    (hPart : req.registry.regionType = .PARTITION)
    (hEmpty : (evaluate req).validResponses = []) :
    (evaluate req).configuredRedundancy = .unavailable "no_valid_member_samples" ∧
    (evaluate req).observedLowRedundancyBuckets = .unavailable "no_valid_member_samples" ∧
    (evaluate req).observedActualRedundancy = .unavailable "no_valid_member_samples" := by
  simp only [evaluate, hValid, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hEmpty ⊢
  simp only [computeMetrics, hPart, hEmpty, List.isEmpty_nil, ↓reduceIte, and_self]

/-- Helper for Theorem 7: Adding a valid deficit partition observation for an expected host
    with no prior error/candidate yields `verdict = .DEGRADED`. -/
theorem adding_partition_deficit_forces_degraded
    (req : DiagRequest) (p : PartitionObservation)
    (hValid : isValidRequest req = true)
    (hPart : req.registry.regionType = .PARTITION)
    (hHost : p.memberId ∈ req.registry.expectedHostingMembers)
    (hNoErr : hostErrorsFor req p.memberId = [])
    (hNoCand : hostCandidatesFor req p.memberId = [])
    (hNotAcc : !(req.registry.expectedAccessorMembers.elem p.memberId ||
      p.accessorOnly || (p.localMaxMemory == some 0)))
    (hPayload : ∃ pl, parsePartitionPayload p = some pl ∧
      obsHasDeficit req.registry.expectedConfiguredRedundancy
        { memberId := p.memberId, payload := pl } = true) :
    let req' : DiagRequest :=
      { req with observations := { req.observations with
        validPartition := p :: req.observations.validPartition } }
    (evaluate req').verdict = .DEGRADED := by
  intro req'
  rcases hPayload with ⟨pl, hParse, hDefObs⟩
  have hValid' : isValidRequest req' = true := hValid
  have hAccFalse : isAccessorMarkedPart req.registry.expectedAccessorMembers p = false := by
    simpa [isAccessorMarkedPart] using hNotAcc
  have hPartNotNe : (req.registry.regionType != .PARTITION) = false := by
    rw [hPart]; rfl
  have hParseNotNone : (parsePartitionPayload p).isNone = false := by
    rw [hParse]; rfl
  have hPartNone : (if p.memberId != p.memberId then none
      else if isAccessorMarkedPart req.registry.expectedAccessorMembers p then
        some "accessor_only_without_storage"
      else if req.registry.regionType != .PARTITION then some "region_type_mismatch"
      else if (parsePartitionPayload p).isNone then
        some "missing_or_invalid_partition_fields"
      else none) = none := by
    simp [hAccFalse, hPartNotNe, hParseNotNone]
  have hErr' : hostErrorsFor req' p.memberId = [] := by
    unfold hostErrorsFor
    dsimp only [req']
    rw [List.filterMap_cons, hPartNone]
    exact hNoErr
  have hOldPartEmpty : (req.observations.validPartition.filterMap fun p0 =>
      if p0.memberId == p.memberId &&
          !isAccessorMarkedPart req.registry.expectedAccessorMembers p0 then
        parsePartitionPayload p0
      else none) = [] := by
    unfold hostCandidatesFor at hNoCand
    dsimp only at hNoCand
    simp only [hPartNotNe, Bool.false_eq_true, ↓reduceIte] at hNoCand
    cases hfp : (req.observations.validPartition.filterMap fun p0 =>
        if p0.memberId == p.memberId &&
            !isAccessorMarkedPart req.registry.expectedAccessorMembers p0 then
          parsePartitionPayload p0
        else none) with
    | nil => rfl
    | cons x xs =>
      have hNe : (x :: xs) ++
          (if (req.registry.regionType != .REPLICATE) = true then []
           else req.observations.validReplicate.filterMap fun r =>
             if r.memberId == p.memberId &&
                !isAccessorMarkedRep req.registry.expectedAccessorMembers r then
               r.replicaPresent.map ValidHostPayload.replicate
             else none) ≠ [] := by simp
      rw [hfp] at hNoCand
      exact absurd hNoCand (dedupEq_ne_nil hNe)
  have hRepNotNe : (req.registry.regionType != .REPLICATE) = true := by
    rw [hPart]; rfl
  have hCand' : hostCandidatesFor req' p.memberId = [pl] := by
    unfold hostCandidatesFor
    dsimp only [req']
    simp only [hPartNotNe, hRepNotNe, Bool.false_eq_true, ↓reduceIte]
    rw [List.filterMap_cons]
    have hCond : (p.memberId == p.memberId &&
        !isAccessorMarkedPart req.registry.expectedAccessorMembers p) = true := by
      simp [hAccFalse]
    simp only [hCond, ↓reduceIte, hParse, hOldPartEmpty, List.cons_append, List.nil_append,
      dedupEq, List.elem_nil, Bool.false_eq_true]
  have hCls : classifyMember req' p.memberId =
      .valid { memberId := p.memberId, payload := pl } := by
    simp [classifyMember, hErr', hCand']
  have hMemExp : p.memberId ∈ sortUniqueStrs req'.registry.expectedHostingMembers :=
    mem_sortUniqueStrs.mpr hHost
  have hObsMem : { memberId := p.memberId, payload := pl } ∈ (classifyExpectedHosts req').1 := by
    simp only [classifyExpectedHosts, List.mem_filterMap]
    refine ⟨classifyMember req' p.memberId, List.mem_map_of_mem hMemExp, ?_⟩
    rw [hCls]
  simp only [evaluate, hValid', Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  have hAny : (classifyExpectedHosts req').1.any
      (obsHasDeficit req'.registry.expectedConfiguredRedundancy) = true := by
    rw [List.any_eq_true]
    exact ⟨{ memberId := p.memberId, payload := pl }, hObsMem, hDefObs⟩
  simp [hAny]

/-- Helper for Theorem 7: Under fixed `expectedHostingMembers` and `¬membershipChanged`,
    removing at least one valid host response (without adding new responders) can NEVER
    produce `.HEALTHY`. -/
theorem same_view_removing_response_never_healthy (req1 req2 : DiagRequest)
    (hValid1 : isValidRequest req1 = true)
    (hValid2 : isValidRequest req2 = true)
    (hSameHosts : req1.registry.expectedHostingMembers = req2.registry.expectedHostingMembers)
    (hSameView1 : req1.membershipChanged = false)
    (hSameView2 : req2.membershipChanged = false)
    (hSubset : ∀ m, m ∈ (evaluate req2).respondedMembers → m ∈ (evaluate req1).respondedMembers) :
    ((∃ m, m ∈ (evaluate req1).respondedMembers ∧ m ∉ (evaluate req2).respondedMembers) →
      (evaluate req2).verdict ≠ .HEALTHY) ∧
    ((evaluate req1).collectionStatus ≠ .COMPLETE →
      (evaluate req2).verdict ≠ .HEALTHY) := by
  have hExpEq : (evaluate req1).expectedMembers = (evaluate req2).expectedMembers := by
    simp [evaluate, hValid1, hValid2, hSameHosts]
  constructor
  · rintro ⟨m, hm1, hm2Not⟩
    have hmExp1 : m ∈ (evaluate req1).expectedMembers :=
      mem_respondedMembers_mem_expected req1 hValid1 m hm1
    have hmExp2 : m ∈ (evaluate req2).expectedMembers := hExpEq ▸ hmExp1
    have hmMiss2 : m ∈ (evaluate req2).missingMembers :=
      (mem_missingMembers_iff req2 hValid2 m).mpr ⟨hmExp2, hm2Not⟩
    have hMissNe2 : (evaluate req2).missingMembers ≠ [] := by
      intro hEmpty; rw [hEmpty] at hmMiss2; cases hmMiss2
    have hNotComplete2 : (evaluate req2).collectionStatus ≠ .COMPLETE := by
      simp only [evaluate, hValid2, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        hSameView2, Bool.false_eq_true]
      split
      · intro h; cases h
      · split
        · intro h; cases h
        · rename_i hMissBool
          have : (classifyExpectedHosts req2).2.1 = [] := by
            cases hc : (classifyExpectedHosts req2).2.1 with
            | nil => rfl
            | cons _ _ => simp [hc] at hMissBool
          simp only [evaluate, hValid2, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hMissNe2
          exact absurd this hMissNe2
    exact partial_or_view_changed_never_healthy req2 hNotComplete2
  · intro hNotComp1
    have hMissNe1 : (evaluate req1).missingMembers ≠ [] := by
      simp only [evaluate, hValid1, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        hSameView1, Bool.false_eq_true] at hNotComp1 ⊢
      by_cases hEmpty1 : (classifyExpectedHosts req1).1.isEmpty = true
      · have hAllEmpty : (classifyExpectedHosts req1).1 = [] := by
          cases hc : (classifyExpectedHosts req1).1 with
          | nil => rfl
          | cons _ _ => rw [hc] at hEmpty1; cases hEmpty1
        have hExpNe : sortUniqueStrs req1.registry.expectedHostingMembers ≠ [] :=
          sortUniqueStrs_nonempty_of_nonempty (validRequest_hosts_nonempty hValid1)
        cases hExp : sortUniqueStrs req1.registry.expectedHostingMembers with
        | nil => exact absurd hExp hExpNe
        | cons m0 _ =>
          have hm0Exp : m0 ∈ sortUniqueStrs req1.registry.expectedHostingMembers := by
            rw [hExp]; exact List.Mem.head _
          have hm0Miss : m0 ∈ (classifyExpectedHosts req1).2.1 :=
            (classifyExpectedHosts_missing_iff req1 m0).mpr
              ⟨hm0Exp, fun obs hobs => by rw [hAllEmpty] at hobs; cases hobs⟩
          intro hMissNil; rw [hMissNil] at hm0Miss; cases hm0Miss
      · have hEmpty1F : (classifyExpectedHosts req1).1.isEmpty = false :=
          Bool.eq_false_iff.mpr hEmpty1
        simp only [hEmpty1F, Bool.false_eq_true, ↓reduceIte] at hNotComp1
        intro hMissNil
        simp [hMissNil] at hNotComp1
    have hExistsMiss1 : ∃ m, m ∈ (evaluate req1).missingMembers := by
      cases hm : (evaluate req1).missingMembers with
      | nil => exact absurd hm hMissNe1
      | cons m _ => exact ⟨m, List.Mem.head _⟩
    rcases hExistsMiss1 with ⟨m, hmMiss1⟩
    have hm1Pair := (mem_missingMembers_iff req1 hValid1 m).mp hmMiss1
    have hmExp2 : m ∈ (evaluate req2).expectedMembers := hExpEq ▸ hm1Pair.1
    have hmNotResp2 : m ∉ (evaluate req2).respondedMembers :=
      fun hm2 => hm1Pair.2 (hSubset m hm2)
    have hmMiss2 : m ∈ (evaluate req2).missingMembers :=
      (mem_missingMembers_iff req2 hValid2 m).mpr ⟨hmExp2, hmNotResp2⟩
    have hNotComplete2 : (evaluate req2).collectionStatus ≠ .COMPLETE := by
      simp only [evaluate, hValid2, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        hSameView2, Bool.false_eq_true]
      split
      · intro h; cases h
      · split
        · intro h; cases h
        · rename_i hMissBool
          have hMissNil : (classifyExpectedHosts req2).2.1 = [] := by
            cases hc : (classifyExpectedHosts req2).2.1 with
            | nil => rfl
            | cons _ _ => simp [hc] at hMissBool
          simp only [evaluate, hValid2, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hmMiss2
          rw [hMissNil] at hmMiss2
          cases hmMiss2
    exact partial_or_view_changed_never_healthy req2 hNotComplete2

/-- Theorem 7 (`same_view_degradation_dominance`):
    Under fixed `expectedHostingMembers` and `¬membershipChanged`:
    (1) any valid host observation exhibiting a deficit forces `verdict = .DEGRADED`
        (both generally and when retaining prior deficit witnesses across added observations);
    (2) removing a valid response from any non-healthy state (or preserving a subset from
        an incomplete state) can NEVER produce `.HEALTHY`. -/
theorem same_view_degradation_dominance (req1 req2 : DiagRequest)
    (hValid1 : isValidRequest req1 = true)
    (hValid2 : isValidRequest req2 = true)
    (hSameHosts : req1.registry.expectedHostingMembers = req2.registry.expectedHostingMembers)
    (hSameView1 : req1.membershipChanged = false)
    (hSameView2 : req2.membershipChanged = false) :
    ((∃ obs ∈ (evaluate req2).validResponses,
        obsHasDeficit req2.registry.expectedConfiguredRedundancy obs = true) →
      (evaluate req2).verdict = .DEGRADED) ∧
    (req1.registry.expectedConfiguredRedundancy = req2.registry.expectedConfiguredRedundancy →
      (evaluate req1).hasDeficit = true →
      (∀ obs ∈ (evaluate req1).validResponses, obs ∈ (evaluate req2).validResponses) →
      (evaluate req2).verdict = .DEGRADED) ∧
    ((evaluate req1).verdict ≠ .HEALTHY →
      (∀ m, m ∈ (evaluate req2).respondedMembers → m ∈ (evaluate req1).respondedMembers) →
      (∃ m, m ∈ (evaluate req1).respondedMembers ∧ m ∉ (evaluate req2).respondedMembers) →
      (evaluate req2).verdict ≠ .HEALTHY) ∧
    ((evaluate req1).collectionStatus ≠ .COMPLETE →
      (∀ m, m ∈ (evaluate req2).respondedMembers → m ∈ (evaluate req1).respondedMembers) →
      (evaluate req2).verdict ≠ .HEALTHY) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hWit
    simp only [evaluate, hValid2, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hWit ⊢
    have hAny : (classifyExpectedHosts req2).1.any
        (obsHasDeficit req2.registry.expectedConfiguredRedundancy) = true :=
      List.any_eq_true.mpr hWit
    simp [hAny]
  · intro hSameRed hDef1 hKeep
    simp only [evaluate, hValid1, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hDef1
    rw [List.any_eq_true] at hDef1
    rcases hDef1 with ⟨obs, hobs1, hobsDef⟩
    have hobs2 : obs ∈ (evaluate req2).validResponses :=
      hKeep obs (by simpa [evaluate, hValid1] using hobs1)
    simp only [evaluate, hValid2, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hobs2 ⊢
    have hAny2 : (classifyExpectedHosts req2).1.any
        (obsHasDeficit req2.registry.expectedConfiguredRedundancy) = true := by
      rw [List.any_eq_true]
      exact ⟨obs, hobs2, hSameRed ▸ hobsDef⟩
    simp [hAny2]
  · intro _hNH1 hSub hRemoved
    exact (same_view_removing_response_never_healthy req1 req2
      hValid1 hValid2 hSameHosts hSameView1 hSameView2 hSub).1 hRemoved
  · intro hNC1 hSub
    exact (same_view_removing_response_never_healthy req1 req2
      hValid1 hValid2 hSameHosts hSameView1 hSameView2 hSub).2 hNC1

/-- Theorem 8a (`read_only_tool_capability_isolation`):
    Every operation resolved via `resolveMcpTool` or parsed via `parseReadOnlyGfsh`
    belongs to the closed `ReadOnlyOp` algebraic type with `ReadOnly` capability
    and `isMutating = false`. Unlisted/mutating MCP tool names resolve to `none`. -/
theorem read_only_tool_capability_isolation :
    (∀ op : ReadOnlyOp, op.capability = .ReadOnly ∧ op.isReadOnly = true ∧ op.isMutating = false) ∧
    (∀ tool : String, ∀ op : ReadOnlyOp,
      resolveMcpTool tool = some op →
      op.capability = .ReadOnly ∧ op.isMutating = false ∧
      (tool = "get_region_redundancy" ∨ tool = "get_member_health" ∨
       tool = "get_gateway_sender_backlog" ∨ tool = "get_disk_store_status")) ∧
    (∀ cmd : String, ∀ op : ReadOnlyOp,
      parseReadOnlyGfsh cmd = some op →
      op.capability = .ReadOnly ∧ op.isMutating = false) ∧
    (resolveMcpTool "rebalance_region" = none ∧
     resolveMcpTool "create_region" = none ∧
     resolveMcpTool "destroy_region" = none ∧
     resolveMcpTool "alter_region" = none ∧
     resolveMcpTool "put_entry" = none ∧
     resolveMcpTool "shutdown_cluster" = none) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro op; cases op <;> exact ⟨rfl, rfl, rfl⟩
  · intro tool op h
    unfold resolveMcpTool at h
    split at h <;> cases h <;> exact ⟨rfl, rfl, by simp⟩
  · intro _ op _
    cases op <;> exact ⟨rfl, rfl⟩
  · decide

private theorem mutatingVerbs_props :
    ∀ v ∈ mutatingVerbs,
      v.toList ≠ [] ∧
      (∀ c ∈ v.toList, isWsChar c = false) ∧
      String.ofList (v.toList.map asciiLowerChar) = v := by
  decide

/-- Theorem 8b (`mutating_gfsh_rejected`):
    Any gfsh command containing a mutating verb token OR starting with any mutating verb
    (`create`, `destroy`, `alter`, `rebalance`, `put`, `remove`, `clear`, `stop`,
    `shutdown`, `deploy`, `undeploy`, `import`, `export`), or containing shell chaining
    metacharacters, is strictly rejected (`= none`) by `parseReadOnlyGfsh`. -/
theorem mutating_gfsh_rejected :
    (∀ cmd : String, (∃ v ∈ mutatingVerbs, v ∈ gfshTokens cmd) →
      parseReadOnlyGfsh cmd = none) ∧
    (∀ v ∈ mutatingVerbs, ∀ rest : String,
      (rest = "" ∨ ∃ cs, rest.toList = ' ' :: cs ∨ rest.toList = '\t' :: cs) →
      parseReadOnlyGfsh (v ++ rest) = none) ∧
    (parseReadOnlyGfsh "describe region --name=/partData; destroy region --name=/partData" = none ∧
     parseReadOnlyGfsh "list members && shutdown --include-locators=true" = none ∧
     parseReadOnlyGfsh "REBALANCE --include-region=/partData" = none) := by
  refine ⟨?_, ?_, ?_⟩
  · intro cmd ⟨v, hv, hTok⟩
    unfold parseReadOnlyGfsh
    by_cases hMeta : hasShellMeta cmd = true
    · simp only [hMeta, ↓reduceIte]
    · have hMetaF : hasShellMeta cmd = false := Bool.eq_false_iff.mpr hMeta
      have hAny : (gfshTokens cmd).any (fun t => mutatingVerbs.contains t) = true := by
        rw [List.any_eq_true]
        exact ⟨v, hTok, List.contains_iff_mem.mpr hv⟩
      simp only [hMetaF, Bool.false_eq_true, ↓reduceIte, hAny]
  · intro v hv rest hRest
    unfold parseReadOnlyGfsh
    by_cases hMeta : hasShellMeta (v ++ rest) = true
    · simp only [hMeta, ↓reduceIte]
    · have hMetaF : hasShellMeta (v ++ rest) = false := Bool.eq_false_iff.mpr hMeta
      have hProp := mutatingVerbs_props v hv
      have hSuf : rest.toList = [] ∨ ∃ c cs, rest.toList = c :: cs ∧ isWsChar c = true := by
        cases hRest with
        | inl hEmpty => subst hEmpty; exact Or.inl rfl
        | inr hWs =>
          rcases hWs with ⟨cs, hSp | hTab⟩
          · exact Or.inr ⟨' ', cs, hSp, rfl⟩
          · exact Or.inr ⟨'\t', cs, hTab, rfl⟩
      have hW := splitWsLowerChars_word_mem v.toList rest.toList hProp.1 hProp.2.1 hSuf
      rw [hProp.2.2] at hW
      have hMemTok : v ∈ gfshTokens (v ++ rest) := by
        simp only [gfshTokens, String.toList_append]
        exact hW
      have hAny : (gfshTokens (v ++ rest)).any (fun t => mutatingVerbs.contains t) = true := by
        rw [List.any_eq_true]
        exact ⟨v, hMemTok, List.contains_iff_mem.mpr hv⟩
      simp only [hMetaF, Bool.false_eq_true, ↓reduceIte, hAny]
  · decide

/-- Constructive 3-member `PARTITION` counterexample:
    2/3 hosts (`server1`, `server2`) report healthy `configured=1, actual=1, low=0, buckets=10`,
    while `server3` times out. Naive responded-only evaluation declares `HEALTHY`,
    whereas `evaluate` emits `PARTIAL`, `UNKNOWN_PARTIAL_COVERAGE`, `2/3 -> 6666 bps -> "0.6666"`. -/
def threeMemberTimeoutCounterexample : DiagRequest :=
  { sampleTime := "2026-12-06T00:00:00Z"
    clusterAlias := "prod-geode"
    regionPath := "/orders"
    evidenceSource := "gfsh_read_only"
    registry := {
      allowlisted := true
      regionType := .PARTITION
      expectedConfiguredRedundancy := some 1
      expectedHostingMembers := ["server1", "server2", "server3"]
      expectedAccessorMembers := []
    }
    membershipChanged := false
    observations := {
      validPartition := [
        { memberId := "server1"
          configuredRedundancy := some 1
          actualRedundancy := some 1
          numBucketsWithoutRedundancy := some 0
          bucketCount := some 10 },
        { memberId := "server2"
          configuredRedundancy := some 1
          actualRedundancy := some 1
          numBucketsWithoutRedundancy := some 0
          bucketCount := some 10 }
      ]
      missingOrError := [
        { memberId := some "server3", reason := "timeout", detail := some "deadline_exceeded" }
      ]
    } }

/-- Naive responder-only evaluator (known-unsafe baseline): inspects only responding hosts
    and ignores missing hosts and membership view changes. -/
def naiveRespondedOnlyVerdict (req : DiagRequest) : Verdict :=
  let validObs := validResponsesOf req
  if validObs.isEmpty then .UNKNOWN_PARTIAL_COVERAGE
  else if validObs.any (obsHasDeficit req.registry.expectedConfiguredRedundancy) then .DEGRADED
  else .HEALTHY

/-- Theorem 9 (`naive_responded_only_counterexample`):
    Witnesses a valid 3-member partition cluster where 1 member times out (`server3`):
    the naive responded-only evaluator falsely produces `.HEALTHY`, whereas `evaluate`
    produces `.PARTIAL`, `.UNKNOWN_PARTIAL_COVERAGE`, `coverage_bps = 6666` (`"0.6666"`),
    and `missing_members = ["server3"]`. -/
theorem naive_responded_only_counterexample :
    isValidRequest threeMemberTimeoutCounterexample = true ∧
    naiveRespondedOnlyVerdict threeMemberTimeoutCounterexample = .HEALTHY ∧
    (evaluate threeMemberTimeoutCounterexample).collectionStatus = .PARTIAL ∧
    (evaluate threeMemberTimeoutCounterexample).verdict = .UNKNOWN_PARTIAL_COVERAGE ∧
    (evaluate threeMemberTimeoutCounterexample).verdict ≠ .HEALTHY ∧
    (evaluate threeMemberTimeoutCounterexample).coverageResponded = 2 ∧
    (evaluate threeMemberTimeoutCounterexample).coverageExpected = 3 ∧
    (evaluate threeMemberTimeoutCounterexample).coverageBps = 6666 ∧
    (evaluate threeMemberTimeoutCounterexample).coverageRatioText = "0.6666" ∧
    (evaluate threeMemberTimeoutCounterexample).missingMembers = ["server3"] := by
  refine ⟨rfl, rfl, rfl, rfl, (fun h => by cases h), rfl, rfl, rfl, rfl, rfl⟩

end GeodeDiagnostics
