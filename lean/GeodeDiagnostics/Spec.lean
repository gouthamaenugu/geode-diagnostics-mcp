/-
  GeodeDiagnostics.Spec
  Pure core Lean 4 specification and total evaluator for Apache Geode region
  diagnostics (PLAN-M1 Section 1.1 & 1.2).
  Zero external dependencies, zero partial definitions, zero sorry.
-/

namespace GeodeDiagnostics

/-! ## Core Diagnostic Enums & Metric Values -/

inductive RegionType where
  | PARTITION
  | REPLICATE
  | UNKNOWN
  deriving Repr, DecidableEq, BEq

inductive CollectionStatus where
  | COMPLETE
  | PARTIAL
  | VIEW_CHANGED
  | ERROR
  deriving Repr, DecidableEq, BEq

inductive Verdict where
  | HEALTHY
  | DEGRADED
  | UNKNOWN_PARTIAL_COVERAGE
  | INVALID_REQUEST
  deriving Repr, DecidableEq, BEq

inductive MetricValue where
  | observed (value : Int)
  | unavailable (reason : String)
  | notApplicable (reason : String)
  deriving Repr, DecidableEq, BEq

def RegionType.asString : RegionType → String
  | .PARTITION => "PARTITION"
  | .REPLICATE => "REPLICATE"
  | .UNKNOWN => "UNKNOWN"

def CollectionStatus.asString : CollectionStatus → String
  | .COMPLETE => "COMPLETE"
  | .PARTIAL => "PARTIAL"
  | .VIEW_CHANGED => "VIEW_CHANGED"
  | .ERROR => "ERROR"

def Verdict.asString : Verdict → String
  | .HEALTHY => "HEALTHY"
  | .DEGRADED => "DEGRADED"
  | .UNKNOWN_PARTIAL_COVERAGE => "UNKNOWN_PARTIAL_COVERAGE"
  | .INVALID_REQUEST => "INVALID_REQUEST"

def Verdict.exitCode : Verdict → Nat
  | .HEALTHY => 0
  | .DEGRADED => 1
  | .UNKNOWN_PARTIAL_COVERAGE => 2
  | .INVALID_REQUEST => 3

/-! ## Read-Only Tool & GFSH Capability Model -/

inductive Capability where
  | ReadOnly
  | Mutating
  deriving Repr, DecidableEq, BEq

inductive ReadOnlyOp where
  | GetRegionRedundancy
  | GetMemberHealth
  | GetGatewaySenderBacklog
  | GetDiskStoreStatus
  deriving Repr, DecidableEq, BEq

def ReadOnlyOp.capability : ReadOnlyOp → Capability
  | _ => .ReadOnly

def ReadOnlyOp.isMutating : ReadOnlyOp → Bool
  | _ => false

def ReadOnlyOp.isReadOnly : ReadOnlyOp → Bool
  | _ => true

def mutatingVerbs : List String :=
  [ "create", "destroy", "alter", "rebalance", "put", "remove", "clear",
    "stop", "shutdown", "deploy", "undeploy", "import", "export" ]

def resolveMcpTool : String → Option ReadOnlyOp
  | "get_region_redundancy" => some .GetRegionRedundancy
  | "get_member_health" => some .GetMemberHealth
  | "get_gateway_sender_backlog" => some .GetGatewaySenderBacklog
  | "get_disk_store_status" => some .GetDiskStoreStatus
  | _ => none

def asciiLowerChar (c : Char) : Char :=
  if 'A' ≤ c && c ≤ 'Z' then Char.ofNat (c.toNat + 32) else c

def asciiLowerStr (s : String) : String :=
  String.ofList (s.toList.map asciiLowerChar)

def isShellMetaChar (c : Char) : Bool :=
  c == ';' || c == '&' || c == '|' || c == '\n' || c == '\r' ||
  c == '`' || c == '$' || c == '<' || c == '>' || c == '(' ||
  c == ')' || c == '\x00'

def isWsChar (c : Char) : Bool :=
  c == ' ' || c == '\t'

def splitWsLowerChars : List Char → List Char → List String
  | [], [] => []
  | [], acc => [String.ofList acc.reverse]
  | c :: cs, acc =>
    if isWsChar c then
      match acc with
      | [] => splitWsLowerChars cs []
      | _ => String.ofList acc.reverse :: splitWsLowerChars cs []
    else
      splitWsLowerChars cs (asciiLowerChar c :: acc)

def gfshTokens (cmd : String) : List String :=
  splitWsLowerChars cmd.toList []

def hasShellMeta (cmd : String) : Bool :=
  cmd.toList.any isShellMetaChar

private def listContainsSubstr (haystack needle : List Char) : Bool :=
  match haystack with
  | [] => needle.isEmpty
  | _ :: rest =>
    if needle.length ≤ haystack.length && haystack.take needle.length == needle then true
    else listContainsSubstr rest needle

private def strContainsSubstr (haystack needle : String) : Bool :=
  listContainsSubstr haystack.toList needle.toList

def parseReadOnlyGfsh (cmd : String) : Option ReadOnlyOp :=
  if hasShellMeta cmd then none
  else
    let toks := gfshTokens cmd
    if toks.any (fun t => mutatingVerbs.contains t) then none
    else
      match toks with
      | "describe" :: "region" :: _ => some .GetRegionRedundancy
      | "list" :: "regions" :: _ => some .GetRegionRedundancy
      | "show" :: "metrics" :: rest =>
        if rest.any (fun t => t.startsWith "--region=" || t == "--region") then
          some .GetRegionRedundancy
        else if rest.any (fun t => strContainsSubstr t "gateway") then
          some .GetGatewaySenderBacklog
        else if rest.any (fun t => strContainsSubstr t "diskstore" || strContainsSubstr t "disk-store") then
          some .GetDiskStoreStatus
        else if rest.any (fun t => t.startsWith "--member=" || t == "--member") then
          some .GetMemberHealth
        else
          some .GetRegionRedundancy
      | "list" :: "members" :: _ => some .GetMemberHealth
      | "describe" :: "member" :: _ => some .GetMemberHealth
      | "list" :: "gateways" :: _ => some .GetGatewaySenderBacklog
      | "describe" :: "gateway-sender" :: _ => some .GetGatewaySenderBacklog
      | "describe" :: "gateway-receiver" :: _ => some .GetGatewaySenderBacklog
      | "list" :: "disk-stores" :: _ => some .GetDiskStoreStatus
      | "describe" :: "disk-store" :: _ => some .GetDiskStoreStatus
      | "show" :: "missing-disk-stores" :: _ => some .GetDiskStoreStatus
      | _ => none

/-! ## Total Sorting & Uniqueness Helpers -/

def insertUniqueStr (x : String) : List String → List String
  | [] => [x]
  | y :: ys =>
    if x == y then y :: ys
    else if x < y then x :: y :: ys
    else y :: insertUniqueStr x ys

def sortUniqueStrs : List String → List String
  | [] => []
  | x :: xs => insertUniqueStr x (sortUniqueStrs xs)

def allUnique : List String → Bool
  | [] => true
  | x :: xs => !(xs.elem x) && allUnique xs

def allNonEmpty : List String → Bool
  | [] => true
  | x :: xs => (x != "") && allNonEmpty xs

def disjointStrs (xs ys : List String) : Bool :=
  xs.all (fun x => !(ys.elem x))

def dedupEq {α : Type} [BEq α] : List α → List α
  | [] => []
  | x :: xs =>
    let rest := dedupEq xs
    if rest.elem x then rest else x :: rest

/-! ## Registry, Observations & Normalized Host Payloads -/

structure ClusterRegistry where
  allowlisted : Bool
  regionType : RegionType
  expectedConfiguredRedundancy : Option Nat
  expectedHostingMembers : List String
  expectedAccessorMembers : List String
  deriving Repr, DecidableEq, BEq

structure PartitionObservation where
  memberId : String
  regionMissingOnHost : Bool := false
  configuredRedundancy : Option Int := none
  actualRedundancy : Option Int := none
  numBucketsWithoutRedundancy : Option Int := none
  bucketCount : Option Int := none
  accessorOnly : Bool := false
  localMaxMemory : Option Int := none
  deriving Repr, DecidableEq, BEq

structure ReplicateObservation where
  memberId : String
  replicaPresent : Option Bool := none
  accessorOnly : Bool := false
  localMaxMemory : Option Int := none
  deriving Repr, DecidableEq, BEq

structure MissingOrErrorObservation where
  memberId : Option String
  reason : String
  detail : Option String := none
  deriving Repr, DecidableEq, BEq

structure Observations where
  validPartition : List PartitionObservation := []
  validReplicate : List ReplicateObservation := []
  missingOrError : List MissingOrErrorObservation := []
  accessorObserved : List String := []
  unexpectedResponder : List String := []
  deriving Repr, DecidableEq, BEq

structure DiagRequest where
  sampleTime : String := ""
  clusterAlias : String := ""
  regionPath : String := ""
  evidenceSource : String := ""
  registry : ClusterRegistry
  membershipChanged : Bool := false
  observations : Observations := {}
  deriving Repr, DecidableEq, BEq

inductive ValidHostPayload where
  | partitionMissingRegion
  | partitionMetrics
      (configuredRedundancy : Nat)
      (actualRedundancy : Nat)
      (numBucketsWithoutRedundancy : Nat)
      (bucketCount : Nat)
  | replicate (replicaPresent : Bool)
  deriving Repr, DecidableEq, BEq

structure ValidHostObs where
  memberId : String
  payload : ValidHostPayload
  deriving Repr, DecidableEq, BEq

structure DeficitWitness where
  memberId : String
  reason : String
  regionMissingOnHost : Option Bool := none
  configuredRedundancy : Option Nat := none
  expectedConfiguredRedundancy : Option Nat := none
  actualRedundancy : Option Nat := none
  numBucketsWithoutRedundancy : Option Nat := none
  bucketCount : Option Nat := none
  replicaPresent : Option Bool := none
  deriving Repr, DecidableEq, BEq

structure DiagResult where
  sampleTime : String
  clusterAlias : String
  regionPath : String
  evidenceSource : String
  regionType : RegionType
  collectionStatus : CollectionStatus
  verdict : Verdict
  exitCode : Nat
  expectedMembers : List String
  respondedMembers : List String
  missingMembers : List String
  accessorMembersObserved : List String
  unexpectedMembers : List String
  coverageResponded : Nat
  coverageExpected : Nat
  coverageBps : Nat
  coverageRatioText : String
  membershipChanged : Bool
  configuredRedundancy : MetricValue
  observedLowRedundancyBuckets : MetricValue
  observedActualRedundancy : MetricValue
  witnesses : List DeficitWitness
  perMemberErrors : List (String × String)
  validResponses : List ValidHostObs
  hasDeficit : Bool
  deriving Repr, DecidableEq, BEq

/-! ## Request Validation & Observation Classification -/

def isValidRegistry (reg : ClusterRegistry) : Bool :=
  reg.allowlisted &&
  (reg.regionType != .UNKNOWN) &&
  (!reg.expectedHostingMembers.isEmpty) &&
  allNonEmpty reg.expectedHostingMembers &&
  allUnique reg.expectedHostingMembers &&
  allNonEmpty reg.expectedAccessorMembers &&
  allUnique reg.expectedAccessorMembers &&
  disjointStrs reg.expectedHostingMembers reg.expectedAccessorMembers &&
  match reg.regionType with
  | .PARTITION => reg.expectedConfiguredRedundancy.isSome
  | .REPLICATE => reg.expectedConfiguredRedundancy.isNone
  | .UNKNOWN => false

def isValidRequest (req : DiagRequest) : Bool :=
  (req.clusterAlias != "") &&
  (req.regionPath != "") &&
  isValidRegistry req.registry

def formatErrorDetail (reason : String) (detail : Option String) : String :=
  match detail with
  | none => reason
  | some d => if d == "" then reason else reason ++ ": " ++ d

def isAccessorMarkedPart (accessors : List String) (p : PartitionObservation) : Bool :=
  accessors.elem p.memberId || p.accessorOnly || (p.localMaxMemory == some 0)

def isAccessorMarkedRep (accessors : List String) (r : ReplicateObservation) : Bool :=
  accessors.elem r.memberId || r.accessorOnly || (r.localMaxMemory == some 0)

def parsePartitionPayload (p : PartitionObservation) : Option ValidHostPayload :=
  if p.regionMissingOnHost then
    some .partitionMissingRegion
  else
    match p.configuredRedundancy, p.actualRedundancy, p.numBucketsWithoutRedundancy, p.bucketCount with
    | some c, some a, some low, some b =>
      if 0 ≤ c && 0 ≤ a && 0 ≤ low && 0 ≤ b then
        some (.partitionMetrics c.toNat a.toNat low.toNat b.toNat)
      else
        none
    | _, _, _, _ => none

def hostErrorsFor (req : DiagRequest) (m : String) : List String :=
  let accessors := req.registry.expectedAccessorMembers
  let fromErr := req.observations.missingOrError.filterMap fun e =>
    if e.memberId == some m then some (formatErrorDetail e.reason e.detail) else none
  let fromAcc :=
    if req.observations.accessorObserved.elem m then ["accessor_only_without_storage"] else []
  let fromUnexp :=
    if req.observations.unexpectedResponder.elem m then ["unexpected_responder_conflict"] else []
  let fromPart := req.observations.validPartition.filterMap fun p =>
    if p.memberId != m then none
    else if isAccessorMarkedPart accessors p then some "accessor_only_without_storage"
    else if req.registry.regionType != .PARTITION then some "region_type_mismatch"
    else if (parsePartitionPayload p).isNone then some "missing_or_invalid_partition_fields"
    else none
  let fromRep := req.observations.validReplicate.filterMap fun r =>
    if r.memberId != m then none
    else if isAccessorMarkedRep accessors r then some "accessor_only_without_storage"
    else if req.registry.regionType != .REPLICATE then some "region_type_mismatch"
    else if r.replicaPresent.isNone then some "missing_replica_present"
    else none
  sortUniqueStrs (fromErr ++ fromAcc ++ fromUnexp ++ fromPart ++ fromRep)

def hostCandidatesFor (req : DiagRequest) (m : String) : List ValidHostPayload :=
  let accessors := req.registry.expectedAccessorMembers
  let fromPart :=
    if req.registry.regionType != .PARTITION then []
    else req.observations.validPartition.filterMap fun p =>
      if p.memberId == m && !(isAccessorMarkedPart accessors p) then parsePartitionPayload p
      else none
  let fromRep :=
    if req.registry.regionType != .REPLICATE then []
    else req.observations.validReplicate.filterMap fun r =>
      if r.memberId == m && !(isAccessorMarkedRep accessors r) then
        r.replicaPresent.map ValidHostPayload.replicate
      else none
  dedupEq (fromPart ++ fromRep)

private def unattributedAggErrors (req : DiagRequest) : List String :=
  sortUniqueStrs <| req.observations.missingOrError.filterMap fun e =>
    match e.memberId with
    | none => some (formatErrorDetail e.reason e.detail)
    | some s => if s == "" then some (formatErrorDetail e.reason e.detail) else none

inductive MemberClassification where
  | valid (obs : ValidHostObs)
  | missing (memberId : String) (err : String)
  deriving Repr, DecidableEq, BEq

def classifyMember (req : DiagRequest) (m : String) : MemberClassification :=
  let errs := hostErrorsFor req m
  let cands := hostCandidatesFor req m
  match errs with
  | e :: _ => .missing m e
  | [] =>
    match cands with
    | [] =>
      let fallback := (unattributedAggErrors req).headD "no_response"
      .missing m fallback
    | [p] => .valid { memberId := m, payload := p }
    | _ :: _ :: _ => .missing m "conflicting_duplicate_observation"

def classifyExpectedHosts (req : DiagRequest) :
    List ValidHostObs × List String × List (String × String) :=
  let expected := sortUniqueStrs req.registry.expectedHostingMembers
  let classified := expected.map (classifyMember req)
  let valids := classified.filterMap fun
    | .valid obs => some obs
    | .missing _ _ => none
  let missings := classified.filterMap fun
    | .valid _ => none
    | .missing m _ => some m
  let errMap := classified.filterMap fun
    | .valid _ => none
    | .missing m e => some (m, e)
  (valids, missings, errMap)

def collectAccessorMembersObserved (req : DiagRequest) : List String :=
  let accessors := req.registry.expectedAccessorMembers
  let raw :=
    req.observations.accessorObserved ++
    (req.observations.validPartition.filterMap fun p =>
      if p.memberId != "" && isAccessorMarkedPart accessors p then some p.memberId else none) ++
    (req.observations.validReplicate.filterMap fun r =>
      if r.memberId != "" && isAccessorMarkedRep accessors r then some r.memberId else none) ++
    (req.observations.missingOrError.filterMap fun e =>
      match e.memberId with
      | some m => if m != "" && accessors.elem m then some m else none
      | none => none) ++
    (req.observations.unexpectedResponder.filter fun m => m != "" && accessors.elem m)
  sortUniqueStrs (raw.filter (fun m => m != ""))

def collectUnexpectedMembers (req : DiagRequest) : List String :=
  let hosts := req.registry.expectedHostingMembers
  let accessors := req.registry.expectedAccessorMembers
  let isUnexpected (m : String) : Bool :=
    m != "" && !(hosts.elem m) && !(accessors.elem m)
  let raw :=
    (req.observations.unexpectedResponder.filter isUnexpected) ++
    (req.observations.validPartition.filterMap fun p =>
      if isUnexpected p.memberId && !(isAccessorMarkedPart accessors p) then some p.memberId else none) ++
    (req.observations.validReplicate.filterMap fun r =>
      if isUnexpected r.memberId && !(isAccessorMarkedRep accessors r) then some r.memberId else none) ++
    (req.observations.missingOrError.filterMap fun e =>
      match e.memberId with
      | some m => if isUnexpected m then some m else none
      | none => none)
  sortUniqueStrs raw

/-! ## Deficit Evaluation & Multi-Host Metric Reductions -/

def obsDeficitReason (expectedRedundancy : Option Nat) (obs : ValidHostObs) : Option String :=
  match obs.payload with
  | .partitionMissingRegion => some "region_missing_on_host"
  | .partitionMetrics cfg act low bkt =>
    let expMismatch := match expectedRedundancy with
      | some expK => cfg != expK
      | none => false
    if expMismatch then some "configured_redundancy_mismatch"
    else if low > 0 then some "buckets_without_redundancy"
    else if bkt > 0 && act < cfg then some "actual_below_configured_redundancy"
    else none
  | .replicate replicaPresent =>
    if !replicaPresent then some "replica_absent"
    else none

def obsHasDeficit (expectedRedundancy : Option Nat) (obs : ValidHostObs) : Bool :=
  (obsDeficitReason expectedRedundancy obs).isSome

def obsToWitness (expectedRedundancy : Option Nat) (obs : ValidHostObs) : Option DeficitWitness :=
  match obsDeficitReason expectedRedundancy obs with
  | none => none
  | some rsn =>
    match obs.payload with
    | .partitionMissingRegion =>
      some {
        memberId := obs.memberId
        reason := rsn
        regionMissingOnHost := some true
        expectedConfiguredRedundancy := expectedRedundancy
      }
    | .partitionMetrics cfg act low bkt =>
      some {
        memberId := obs.memberId
        reason := rsn
        regionMissingOnHost := some false
        configuredRedundancy := some cfg
        expectedConfiguredRedundancy := expectedRedundancy
        actualRedundancy := some act
        numBucketsWithoutRedundancy := some low
        bucketCount := some bkt
      }
    | .replicate replicaPresent =>
      some {
        memberId := obs.memberId
        reason := rsn
        replicaPresent := some replicaPresent
      }

def listMaxNat : List Nat → Nat
  | [] => 0
  | x :: xs => xs.foldl max x

def listMinNat : List Nat → Nat
  | [] => 0
  | x :: xs => xs.foldl min x

def computeMetrics (reg : ClusterRegistry) (validObs : List ValidHostObs) :
    MetricValue × MetricValue × MetricValue :=
  match reg.regionType with
  | .REPLICATE =>
    (.notApplicable "replicated_region",
     .notApplicable "replicated_region",
     .notApplicable "replicated_region")
  | .PARTITION =>
    if validObs.isEmpty then
      (.unavailable "no_valid_member_samples",
       .unavailable "no_valid_member_samples",
       .unavailable "no_valid_member_samples")
    else
      let cfgMetric := match reg.expectedConfiguredRedundancy with
        | some k => MetricValue.observed (Int.ofNat k)
        | none => MetricValue.unavailable "missing_expected_redundancy"
      let nonMissing := validObs.filterMap fun o =>
        match o.payload with
        | .partitionMetrics _cfg act low bkt => some (act, low, bkt)
        | _ => none
      if nonMissing.isEmpty then
        (cfgMetric,
         .unavailable "all_valid_responders_missing_region",
         .unavailable "all_valid_responders_missing_region")
      else
        let lowVal := listMaxNat (nonMissing.map fun x => x.2.1)
        let withBuckets := nonMissing.filter fun x => x.2.2 > 0
        let actualPool := if withBuckets.isEmpty then nonMissing else withBuckets
        let actVal := listMinNat (actualPool.map fun x => x.1)
        (cfgMetric, .observed (Int.ofNat lowVal), .observed (Int.ofNat actVal))
  | .UNKNOWN =>
    (.unavailable "unknown_region_type",
     .unavailable "unknown_region_type",
     .unavailable "unknown_region_type")

def computeCoverageBps (responded expected : Nat) : Nat :=
  if expected == 0 then 0 else (responded * 10000) / expected

def formatCoverageRatio (bps : Nat) : String :=
  let whole := bps / 10000
  let frac := bps % 10000
  let d3 := frac / 1000
  let d2 := (frac / 100) % 10
  let d1 := (frac / 10) % 10
  let d0 := frac % 10
  s!"{whole}.{d3}{d2}{d1}{d0}"

/-! ## Total Diagnostic Evaluator -/

def validResponsesOf (req : DiagRequest) : List ValidHostObs :=
  if isValidRequest req then (classifyExpectedHosts req).1 else []

def missingMembersOf (req : DiagRequest) : List String :=
  if isValidRequest req then (classifyExpectedHosts req).2.1
  else sortUniqueStrs req.registry.expectedHostingMembers

def hasDeficitOf (req : DiagRequest) : Bool :=
  (validResponsesOf req).any (obsHasDeficit req.registry.expectedConfiguredRedundancy)

def evaluate (req : DiagRequest) : DiagResult :=
  let expectedMembers := sortUniqueStrs req.registry.expectedHostingMembers
  let accObs := collectAccessorMembersObserved req
  let unexpObs := collectUnexpectedMembers req
  if !isValidRequest req then
    {
      sampleTime := req.sampleTime
      clusterAlias := req.clusterAlias
      regionPath := req.regionPath
      evidenceSource := req.evidenceSource
      regionType := req.registry.regionType
      collectionStatus := .ERROR
      verdict := .INVALID_REQUEST
      exitCode := Verdict.INVALID_REQUEST.exitCode
      expectedMembers := expectedMembers
      respondedMembers := []
      missingMembers := expectedMembers
      accessorMembersObserved := accObs
      unexpectedMembers := unexpObs
      coverageResponded := 0
      coverageExpected := expectedMembers.length
      coverageBps := 0
      coverageRatioText := "0.0000"
      membershipChanged := req.membershipChanged
      configuredRedundancy := .unavailable "invalid_request"
      observedLowRedundancyBuckets := .unavailable "invalid_request"
      observedActualRedundancy := .unavailable "invalid_request"
      witnesses := []
      perMemberErrors := []
      validResponses := []
      hasDeficit := false
    }
  else
    let (validObs, missing, errMap) := classifyExpectedHosts req
    let responded := validObs.map (·.memberId)
    let hasDef := validObs.any (obsHasDeficit req.registry.expectedConfiguredRedundancy)
    let status : CollectionStatus :=
      if req.membershipChanged then .VIEW_CHANGED
      else if validObs.isEmpty then .ERROR
      else if !missing.isEmpty then .PARTIAL
      else .COMPLETE
    let verdict : Verdict :=
      if hasDef then .DEGRADED
      else if status != .COMPLETE then .UNKNOWN_PARTIAL_COVERAGE
      else .HEALTHY
    let (mCfg, mLow, mAct) := computeMetrics req.registry validObs
    let covResp := responded.length
    let covExp := expectedMembers.length
    let bps := computeCoverageBps covResp covExp
    let ratioText := formatCoverageRatio bps
    let witnesses := validObs.filterMap (obsToWitness req.registry.expectedConfiguredRedundancy)
    {
      sampleTime := req.sampleTime
      clusterAlias := req.clusterAlias
      regionPath := req.regionPath
      evidenceSource := req.evidenceSource
      regionType := req.registry.regionType
      collectionStatus := status
      verdict := verdict
      exitCode := verdict.exitCode
      expectedMembers := expectedMembers
      respondedMembers := responded
      missingMembers := missing
      accessorMembersObserved := accObs
      unexpectedMembers := unexpObs
      coverageResponded := covResp
      coverageExpected := covExp
      coverageBps := bps
      coverageRatioText := ratioText
      membershipChanged := req.membershipChanged
      configuredRedundancy := mCfg
      observedLowRedundancyBuckets := mLow
      observedActualRedundancy := mAct
      witnesses := witnesses
      perMemberErrors := errMap
      validResponses := validObs
      hasDeficit := hasDef
    }

end GeodeDiagnostics
