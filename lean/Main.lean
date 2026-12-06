/-
  Main.lean (`geode_diag_lean`)
  CLI entry point accepting a JSON file path or `-` (stdin), evaluating
  `geode.diag.input.v1` via `GeodeDiagnostics.Spec.evaluate`, and emitting
  canonical `geode.diag.receipt.v1` JSON with `receipt_sha256` and exit code.
-/
import GeodeDiagnostics.Sha256
import GeodeDiagnostics.Spec

namespace Cli

open GeodeDiagnostics

/-! ## Total Sorting & Canonical JSON Helpers -/

private def msortAux {α : Type} (lt : α → α → Bool) : Nat → List α → List α
  | 0, xs => xs
  | _ + 1, [] => []
  | _ + 1, [x] => [x]
  | n + 1, xs =>
    let rec split (a b : List α) : List α → List α × List α
      | [] => (a, b)
      | [x] => (x :: a, b)
      | x :: y :: rest => split (x :: a) (y :: b) rest
    let rec merge (acc : List α) : List α → List α → List α
      | [], ys => acc.reverse ++ ys
      | xs, [] => acc.reverse ++ xs
      | x :: xs', y :: ys' =>
        if lt y x then merge (y :: acc) (x :: xs') ys'
        else merge (x :: acc) xs' (y :: ys')
    let (l, r) := split [] [] xs
    merge [] (msortAux lt n l) (msortAux lt n r)

private def msort {α : Type} (lt : α → α → Bool) (xs : List α) : List α :=
  msortAux lt (xs.length + 1) xs

private def hex4Escape (n : Nat) : String :=
  "\\u" ++ String.ofList [
    hexDigitLower ((n >>> 12) &&& 0xF),
    hexDigitLower ((n >>> 8) &&& 0xF),
    hexDigitLower ((n >>> 4) &&& 0xF),
    hexDigitLower (n &&& 0xF)
  ]

inductive JVal where
  | null
  | bool (v : Bool)
  | int (v : Int)
  | floatNum
  | str (v : String)
  | arr (v : List JVal)
  | obj (v : List (String × JVal))

private def isCont (b : UInt8) : Bool := (b &&& 0xC0) == 0x80

private partial def decodeUtf8Loop (raw : ByteArray) (i : Nat) (acc : List Char) :
    Except String String :=
  if i >= raw.size then .ok (String.ofList acc.reverse)
  else
    let b0 := raw[i]!
    if b0 < 0x80 then
      decodeUtf8Loop raw (i + 1) (Char.ofNat b0.toNat :: acc)
    else if (b0 &&& 0xE0) == 0xC0 then
      if i + 1 >= raw.size then .error "invalid UTF-8"
      else
        let b1 := raw[i + 1]!
        if b0 < 0xC2 || !isCont b1 then .error "invalid UTF-8"
        else
          let cp := ((b0 &&& 0x1F).toNat <<< 6) ||| (b1 &&& 0x3F).toNat
          decodeUtf8Loop raw (i + 2) (Char.ofNat cp :: acc)
    else if (b0 &&& 0xF0) == 0xE0 then
      if i + 2 >= raw.size then .error "invalid UTF-8"
      else
        let b1 := raw[i + 1]!; let b2 := raw[i + 2]!
        if !isCont b1 || !isCont b2 || (b0 == 0xE0 && b1 < 0xA0) || (b0 == 0xED && b1 >= 0xA0) then
          .error "invalid UTF-8"
        else
          let cp := ((b0 &&& 0x0F).toNat <<< 12) ||| ((b1 &&& 0x3F).toNat <<< 6) ||| (b2 &&& 0x3F).toNat
          decodeUtf8Loop raw (i + 3) (Char.ofNat cp :: acc)
    else if (b0 &&& 0xF8) == 0xF0 then
      if i + 3 >= raw.size then .error "invalid UTF-8"
      else
        let b1 := raw[i + 1]!; let b2 := raw[i + 2]!; let b3 := raw[i + 3]!
        if !isCont b1 || !isCont b2 || !isCont b3 ||
           (b0 == 0xF0 && b1 < 0x90) || b0 > 0xF4 || (b0 == 0xF4 && b1 >= 0x90) then
          .error "invalid UTF-8"
        else
          let cp := ((b0 &&& 0x07).toNat <<< 18) ||| ((b1 &&& 0x3F).toNat <<< 12) |||
                    ((b2 &&& 0x3F).toNat <<< 6) ||| (b3 &&& 0x3F).toNat
          decodeUtf8Loop raw (i + 4) (Char.ofNat cp :: acc)
    else .error "invalid UTF-8"

private def decodeUtf8Strict (raw : ByteArray) : Except String String :=
  decodeUtf8Loop raw 0 []

private def escapeChars (acc : List String) : List Char → String
  | [] => String.join (acc.reverse ++ ["\""])
  | c :: rest =>
    let cp := c.toNat
    let piece :=
      if c == '"' then "\\\""
      else if c == '\\' then "\\\\"
      else if cp == 0x08 then "\\b"
      else if cp == 0x0C then "\\f"
      else if cp == 0x0A then "\\n"
      else if cp == 0x0D then "\\r"
      else if cp == 0x09 then "\\t"
      else if cp < 0x20 then hex4Escape cp
      else if cp < 0x80 then String.singleton c
      else if cp <= 0xFFFF then hex4Escape cp
      else
        let v := cp - 0x10000
        hex4Escape (0xD800 + (v >>> 10)) ++ hex4Escape (0xDC00 + (v &&& 0x3FF))
    escapeChars (piece :: acc) rest

private def escapeJsonString (s : String) : String :=
  escapeChars ["\""] s.toList

private partial def canonicalJsonStr : JVal → String
  | .null => "null"
  | .bool true => "true"
  | .bool false => "false"
  | .int v => toString v
  | .floatNum => "0.0"
  | .str s => escapeJsonString s
  | .arr xs => "[" ++ String.intercalate "," (xs.map canonicalJsonStr) ++ "]"
  | .obj kvs =>
    let sorted := msort (fun a b => a.1 < b.1) kvs
    let parts := sorted.map (fun (k, v) => escapeJsonString k ++ ":" ++ canonicalJsonStr v)
    "{" ++ String.intercalate "," parts ++ "}"

/-! ## Strict JSON Parser over Validated UTF-8 `ByteArray` -/

private def parseHexDigit (b : UInt8) : Option Nat :=
  if 48 <= b && b <= 57 then some (b.toNat - 48)
  else if 65 <= b && b <= 70 then some (b.toNat - 55)
  else if 97 <= b && b <= 102 then some (b.toNat - 87)
  else none

private def parseHex4 (bs : ByteArray) (p : Nat) : Except String (Nat × Nat) :=
  if p + 4 > bs.size then .error "unterminated unicode escape"
  else match parseHexDigit bs[p]!, parseHexDigit bs[p + 1]!, parseHexDigit bs[p + 2]!, parseHexDigit bs[p + 3]! with
    | some d0, some d1, some d2, some d3 =>
      .ok (((d0 * 16 + d1) * 16 + d2) * 16 + d3, p + 4)
    | _, _, _, _ => .error "invalid unicode escape"

private partial def skipWs (bs : ByteArray) (i : Nat) : Nat :=
  if i < bs.size then
    let b := bs[i]!
    if b == 0x20 || b == 0x09 || b == 0x0A || b == 0x0D then skipWs bs (i + 1) else i
  else i

private partial def parseJsonStrLoop (bs : ByteArray) (i : Nat) (raw : ByteArray) (acc : String) :
    Except String (String × Nat) :=
  if i >= bs.size then .error "unterminated JSON string"
  else
    let b := bs[i]!
    if b == 0x22 then
      if raw.isEmpty then .ok (acc, i + 1)
      else match decodeUtf8Strict raw with
        | .ok s => .ok (acc ++ s, i + 1)
        | .error e => .error e
    else if b < 0x20 then .error "control character in JSON string"
    else if b == 0x5C then do
      let acc' ← if raw.isEmpty then .ok acc else do pure (acc ++ (← decodeUtf8Strict raw))
      let i1 := i + 1
      if i1 >= bs.size then throw "unterminated escape"
      let esc := bs[i1]!
      let i2 := i1 + 1
      if esc == 0x22 then parseJsonStrLoop bs i2 ByteArray.empty (acc'.push '"')
      else if esc == 0x5C then parseJsonStrLoop bs i2 ByteArray.empty (acc'.push '\\')
      else if esc == 0x2F then parseJsonStrLoop bs i2 ByteArray.empty (acc'.push '/')
      else if esc == 0x62 then parseJsonStrLoop bs i2 ByteArray.empty (acc'.push (Char.ofNat 0x08))
      else if esc == 0x66 then parseJsonStrLoop bs i2 ByteArray.empty (acc'.push (Char.ofNat 0x0C))
      else if esc == 0x6E then parseJsonStrLoop bs i2 ByteArray.empty (acc'.push '\n')
      else if esc == 0x72 then parseJsonStrLoop bs i2 ByteArray.empty (acc'.push '\r')
      else if esc == 0x74 then parseJsonStrLoop bs i2 ByteArray.empty (acc'.push '\t')
      else if esc == 0x75 then
        let (u1, p1) ← parseHex4 bs i2
        if 0xD800 <= u1 && u1 <= 0xDBFF then
          if p1 + 2 > bs.size || bs[p1]! != 0x5C || bs[p1 + 1]! != 0x75 then
            throw "unpaired surrogate"
          let (u2, p2) ← parseHex4 bs (p1 + 2)
          if !(0xDC00 <= u2 && u2 <= 0xDFFF) then throw "unpaired surrogate"
          let cp := 0x10000 + ((u1 - 0xD800) <<< 10) + (u2 - 0xDC00)
          parseJsonStrLoop bs p2 ByteArray.empty (acc'.push (Char.ofNat cp))
        else if 0xDC00 <= u1 && u1 <= 0xDFFF then
          throw "unpaired surrogate"
        else
          parseJsonStrLoop bs p1 ByteArray.empty (acc'.push (Char.ofNat u1))
      else throw "invalid JSON escape"
    else
      parseJsonStrLoop bs (i + 1) (raw.push b) acc

private def parseJsonStr (bs : ByteArray) (p0 : Nat) : Except String (String × Nat) :=
  if p0 >= bs.size || bs[p0]! != 0x22 then .error "expected string"
  else parseJsonStrLoop bs (p0 + 1) ByteArray.empty ""

private def isDigitByte (b : UInt8) : Bool := 48 <= b && b <= 57

private partial def scanDigits (bs : ByteArray) (i acc : Nat) : Nat × Nat :=
  if i < bs.size && isDigitByte bs[i]! then
    scanDigits bs (i + 1) (acc * 10 + (bs[i]!.toNat - 48))
  else (i, acc)

private def matchBytesAt (bs : ByteArray) (p : Nat) (lit : ByteArray) : Bool :=
  let rec go (i : Nat) : Bool :=
    if i < lit.size then if bs[p + i]! == lit[i]! then go (i + 1) else false
    else true
  p + lit.size <= bs.size && go 0

private def parseJsonNum (bs : ByteArray) (p0 : Nat) : Except String (JVal × Nat) := do
  let neg := p0 < bs.size && bs[p0]! == 0x2D
  let i0 := if neg then p0 + 1 else p0
  if i0 >= bs.size then throw "invalid JSON number"
  let b0 := bs[i0]!
  if b0 == 0x4E || b0 == 0x49 then throw "non-finite JSON number"
  let (i1, acc) ←
    if b0 == 0x30 then
      if i0 + 1 < bs.size && isDigitByte bs[i0 + 1]! then throw "leading zero in JSON number"
      else .ok (i0 + 1, 0)
    else if 49 <= b0 && b0 <= 57 then
      .ok (scanDigits bs i0 0)
    else
      throw "invalid JSON number"
  let (i2, isFloat1) ←
    if i1 < bs.size && bs[i1]! == 0x2E then
      if i1 + 1 >= bs.size || !isDigitByte bs[i1 + 1]! then throw "invalid JSON fraction"
      else .ok ((scanDigits bs (i1 + 1) 0).1, true)
    else .ok (i1, false)
  let (i3, isFloat2) ←
    if i2 < bs.size && (bs[i2]! == 0x65 || bs[i2]! == 0x45) then
      let ie := if i2 + 1 < bs.size && (bs[i2 + 1]! == 0x2B || bs[i2 + 1]! == 0x2D) then i2 + 2 else i2 + 1
      if ie >= bs.size || !isDigitByte bs[ie]! then throw "invalid JSON exponent"
      else .ok ((scanDigits bs ie 0).1, true)
    else .ok (i2, false)
  if isFloat1 || isFloat2 then return (.floatNum, i3)
  return (.int (if neg then -(Int.ofNat acc) else Int.ofNat acc), i3)

private partial def parseJsonVal (bs : ByteArray) (p0 : Nat) : Except String (JVal × Nat) := do
  let p := skipWs bs p0
  if p >= bs.size then throw "unexpected end of JSON"
  let b := bs[p]!
  if b == 0x7B then
    let p1 := skipWs bs (p + 1)
    if p1 < bs.size && bs[p1]! == 0x7D then return (.obj [], p1 + 1)
    parseObj bs p1 []
  else if b == 0x5B then
    let p1 := skipWs bs (p + 1)
    if p1 < bs.size && bs[p1]! == 0x5D then return (.arr [], p1 + 1)
    parseArr bs p1 []
  else if b == 0x22 then
    let (s, p1) ← parseJsonStr bs p
    return (.str s, p1)
  else if b == 0x74 && matchBytesAt bs p "true".toUTF8 then return (.bool true, p + 4)
  else if b == 0x66 && matchBytesAt bs p "false".toUTF8 then return (.bool false, p + 5)
  else if b == 0x6E && matchBytesAt bs p "null".toUTF8 then return (.null, p + 4)
  else if matchBytesAt bs p "NaN".toUTF8 || matchBytesAt bs p "Infinity".toUTF8 then
    throw "non-finite JSON number"
  else
    parseJsonNum bs p
where
  parseObj (bs : ByteArray) (i : Nat) (acc : List (String × JVal)) : Except String (JVal × Nat) := do
    let (k, p1) ← parseJsonStr bs (skipWs bs i)
    if acc.any (fun (ek, _) => ek == k) then throw "duplicate JSON object member"
    let p2 := skipWs bs p1
    if p2 >= bs.size || bs[p2]! != 0x3A then throw "expected ':'"
    let (v, p3) ← parseJsonVal bs (p2 + 1)
    let acc' := (k, v) :: acc
    let p4 := skipWs bs p3
    if p4 >= bs.size then throw "unterminated object"
    if bs[p4]! == 0x7D then return (.obj acc'.reverse, p4 + 1)
    if bs[p4]! != 0x2C then throw "expected ',' or '}'"
    parseObj bs (skipWs bs (p4 + 1)) acc'
  parseArr (bs : ByteArray) (i : Nat) (acc : List JVal) : Except String (JVal × Nat) := do
    let (v, p1) ← parseJsonVal bs i
    let acc' := v :: acc
    let p2 := skipWs bs p1
    if p2 >= bs.size then throw "unterminated array"
    if bs[p2]! == 0x5D then return (.arr acc'.reverse, p2 + 1)
    if bs[p2]! != 0x2C then throw "expected ',' or ']'"
    parseArr bs (skipWs bs (p2 + 1)) acc'

private def readJson (raw : ByteArray) : Except String JVal := do
  let _ ← decodeUtf8Strict raw
  let (v, p) ← parseJsonVal raw 0
  if skipWs raw p != raw.size then throw "trailing data in JSON"
  return v

/-! ## JSON Input Decoder (`geode.diag.input.v1`) -/

private def objGet? (pairs : List (String × JVal)) (k : String) : Option JVal :=
  (pairs.find? (fun (ek, _) => ek == k)).map (·.2)

private def objGetReq (pairs : List (String × JVal)) (k : String) : Except String JVal :=
  match objGet? pairs k with | some v => .ok v | none => .error s!"missing field: {k}"

private def asMapping : JVal → Except String (List (String × JVal))
  | .obj pairs => .ok pairs
  | _ => .error "expected object"

private def asArray : JVal → Except String (List JVal)
  | .arr xs => .ok xs
  | _ => .error "expected array"

private def asStr : JVal → Except String String
  | .str s =>
    if s.toList.any (· == '\x00') then .error "NUL in string"
    else .ok s
  | _ => .error "expected string"

private def asNonemptyStr : JVal → Except String String
  | .str s =>
    if s == "" then .error "expected nonempty string"
    else if s.toList.any (· == '\x00') then .error "NUL in string"
    else .ok s
  | _ => .error "expected nonempty string"

private def asBool : JVal → Except String Bool
  | .bool b => .ok b
  | _ => .error "expected boolean"

private def asInt : JVal → Except String Int
  | .int n => .ok n
  | _ => .error "expected integer"

private def optInt (pairs : List (String × JVal)) (k : String) : Except String (Option Int) :=
  match objGet? pairs k with
  | none | some .null => .ok none
  | some v => return some (← asInt v)

private def optBool (pairs : List (String × JVal)) (k : String) (default : Bool) : Except String Bool :=
  match objGet? pairs k with
  | none | some .null => .ok default
  | some v => asBool v

private def optStr (pairs : List (String × JVal)) (k : String) : Except String (Option String) :=
  match objGet? pairs k with
  | none | some .null => .ok none
  | some v => return some (← asStr v)

private def parseStrList (v : JVal) : Except String (List String) := do
  let xs ← asArray v
  xs.mapM asStr

private def optMemberRefList (pairs : List (String × JVal)) (k : String) : Except String (List String) := do
  match objGet? pairs k with
  | none | some .null => return []
  | some v =>
    let xs ← asArray v
    xs.mapM fun item =>
      match item with
      | .str s => asStr (.str s)
      | .obj m => do
        let mv ← objGetReq m "member_id"
        asStr mv
      | _ => throw s!"invalid member entry in {k}"

private def parseRegionTypeStr : String → RegionType
  | "PARTITION" => .PARTITION
  | "REPLICATE" => .REPLICATE
  | _ => .UNKNOWN

private def parseInputRequest (raw : ByteArray) : Except String DiagRequest := do
  let root ← readJson raw
  let top ← asMapping root
  let schemaVer ← asStr (← objGetReq top "schema_version")
  if schemaVer != "geode.diag.input.v1" then
    throw "unsupported schema_version"
  let sampleTime ← asStr (← objGetReq top "sample_time")
  let clusterAlias ← asStr (← objGetReq top "cluster_alias")
  let regionPath ← asStr (← objGetReq top "region_path")
  let evidenceSource ← asStr (← objGetReq top "evidence_source")
  let regPairs ← asMapping (← objGetReq top "registry")
  let allowlisted ← asBool (← objGetReq regPairs "allowlisted")
  let regionType := parseRegionTypeStr (← asStr (← objGetReq regPairs "region_type"))
  let expRed? ← match objGet? regPairs "expected_configured_redundancy" with
    | none | some .null => pure none
    | some v =>
      let n ← asInt v
      if n < 0 then throw "negative expected_configured_redundancy"
      else pure (some n.toNat)
  let expHosts ← parseStrList (← objGetReq regPairs "expected_hosting_members")
  let expAccessors ← match objGet? regPairs "expected_accessor_members" with
    | none | some .null => pure []
    | some v => parseStrList v
  let membershipChanged ← asBool (← objGetReq top "membership_changed")
  let obsPairs ← asMapping (← objGetReq top "observations")
  let validParts ← match objGet? obsPairs "valid_partition" with
    | none | some .null => pure []
    | some v =>
      (← asArray v).mapM fun item => do
        let p ← asMapping item
        let mid ← asNonemptyStr (← objGetReq p "member_id")
        pure ({
          memberId := mid
          regionMissingOnHost := ← optBool p "region_missing_on_host" false
          configuredRedundancy := ← optInt p "configured_redundancy"
          actualRedundancy := ← optInt p "actual_redundancy"
          numBucketsWithoutRedundancy := ← optInt p "num_buckets_without_redundancy"
          bucketCount := ← optInt p "bucket_count"
          accessorOnly := ← optBool p "accessor_only" false
          localMaxMemory := ← optInt p "local_max_memory"
        } : PartitionObservation)
  let validReps ← match objGet? obsPairs "valid_replicate" with
    | none | some .null => pure []
    | some v =>
      (← asArray v).mapM fun item => do
        let r ← asMapping item
        let mid ← asNonemptyStr (← objGetReq r "member_id")
        let repPres ← match objGet? r "replica_present" with
          | none | some .null => pure none
          | some bv => pure (some (← asBool bv))
        pure ({
          memberId := mid
          replicaPresent := repPres
          accessorOnly := ← optBool r "accessor_only" false
          localMaxMemory := ← optInt r "local_max_memory"
        } : ReplicateObservation)
  let missErrs ← match objGet? obsPairs "missing_or_error" with
    | none | some .null => pure []
    | some v =>
      (← asArray v).mapM fun item => do
        let e ← asMapping item
        let mid? ← optStr e "member_id"
        let rsn ← asNonemptyStr (← objGetReq e "reason")
        let det? ← optStr e "detail"
        pure ({
          memberId := mid?
          reason := rsn
          detail := det?
        } : MissingOrErrorObservation)
  let accObs ← optMemberRefList obsPairs "accessor_observed"
  let unexpResp ← optMemberRefList obsPairs "unexpected_responder"
  pure {
    sampleTime := sampleTime
    clusterAlias := clusterAlias
    regionPath := regionPath
    evidenceSource := evidenceSource
    registry := {
      allowlisted := allowlisted
      regionType := regionType
      expectedConfiguredRedundancy := expRed?
      expectedHostingMembers := expHosts
      expectedAccessorMembers := expAccessors
    }
    membershipChanged := membershipChanged
    observations := {
      validPartition := validParts
      validReplicate := validReps
      missingOrError := missErrs
      accessorObserved := accObs
      unexpectedResponder := unexpResp
    }
  }

/-! ## Canonical Output Receipt Encoder (`geode.diag.receipt.v1`) -/

private def metricToJson : MetricValue → JVal
  | .observed v => .obj [("state", .str "observed"), ("value", .int v)]
  | .unavailable r => .obj [("state", .str "unavailable"), ("reason", .str r)]
  | .notApplicable r => .obj [("state", .str "not_applicable"), ("reason", .str r)]

private def optNatJson : Option Nat → JVal
  | none => .null
  | some n => .int (Int.ofNat n)

private def witnessToJson (regionType : RegionType) (w : DeficitWitness) : JVal :=
  match regionType with
  | .REPLICATE =>
    .obj [
      ("member_id", .str w.memberId),
      ("reason", .str w.reason),
      ("replica_present", .bool (w.replicaPresent.getD false))
    ]
  | _ =>
    .obj [
      ("member_id", .str w.memberId),
      ("reason", .str w.reason),
      ("region_missing_on_host", .bool (w.regionMissingOnHost.getD false)),
      ("configured_redundancy", optNatJson w.configuredRedundancy),
      ("expected_configured_redundancy", optNatJson w.expectedConfiguredRedundancy),
      ("actual_redundancy", optNatJson w.actualRedundancy),
      ("num_buckets_without_redundancy", optNatJson w.numBucketsWithoutRedundancy),
      ("bucket_count", optNatJson w.bucketCount)
    ]

private def resultToBaseFields (res : DiagResult) : List (String × JVal) :=
  [
    ("schema_version", .str "geode.diag.receipt.v1"),
    ("sample_time", .str res.sampleTime),
    ("cluster_alias", .str res.clusterAlias),
    ("region_path", .str res.regionPath),
    ("evidence_source", .str res.evidenceSource),
    ("region_type", .str res.regionType.asString),
    ("collection_status", .str res.collectionStatus.asString),
    ("verdict", .str res.verdict.asString),
    ("exit_code", .int (Int.ofNat res.exitCode)),
    ("expected_members", .arr (res.expectedMembers.map JVal.str)),
    ("responded_members", .arr (res.respondedMembers.map JVal.str)),
    ("missing_members", .arr (res.missingMembers.map JVal.str)),
    ("accessor_members_observed", .arr (res.accessorMembersObserved.map JVal.str)),
    ("unexpected_members", .arr (res.unexpectedMembers.map JVal.str)),
    ("coverage_responded", .int (Int.ofNat res.coverageResponded)),
    ("coverage_expected", .int (Int.ofNat res.coverageExpected)),
    ("coverage_bps", .int (Int.ofNat res.coverageBps)),
    ("coverage_ratio_text", .str res.coverageRatioText),
    ("membership_changed", .bool res.membershipChanged),
    ("configured_redundancy", metricToJson res.configuredRedundancy),
    ("observed_low_redundancy_buckets", metricToJson res.observedLowRedundancyBuckets),
    ("observed_actual_redundancy", metricToJson res.observedActualRedundancy),
    ("witnesses", .arr (res.witnesses.map (witnessToJson res.regionType))),
    ("per_member_errors", .obj (res.perMemberErrors.map fun (m, e) => (m, .str e)))
  ]

private def invalidRequestResult : DiagResult :=
  {
    sampleTime := ""
    clusterAlias := ""
    regionPath := ""
    evidenceSource := ""
    regionType := .UNKNOWN
    collectionStatus := .ERROR
    verdict := .INVALID_REQUEST
    exitCode := Verdict.INVALID_REQUEST.exitCode
    expectedMembers := []
    respondedMembers := []
    missingMembers := []
    accessorMembersObserved := []
    unexpectedMembers := []
    coverageResponded := 0
    coverageExpected := 0
    coverageBps := 0
    coverageRatioText := "0.0000"
    membershipChanged := false
    configuredRedundancy := .unavailable "invalid_request"
    observedLowRedundancyBuckets := .unavailable "invalid_request"
    observedActualRedundancy := .unavailable "invalid_request"
    witnesses := []
    perMemberErrors := []
    validResponses := []
    hasDeficit := false
  }

private def receiptWithHash (res : DiagResult) : UInt32 × JVal :=
  let base := resultToBaseFields res
  let canonicalNoHash := canonicalJsonStr (.obj base)
  let digest := sha256ByteArray canonicalNoHash.toUTF8
  let fullObj := JVal.obj (("receipt_sha256", .str digest) :: base)
  (UInt32.ofNat res.exitCode, fullObj)

private def runBytes (raw : ByteArray) : UInt32 × JVal :=
  match parseInputRequest raw with
  | .error _ => receiptWithHash invalidRequestResult
  | .ok req => receiptWithHash (evaluate req)

private partial def readStdinAll (acc : ByteArray) : IO ByteArray := do
  let stdin ← IO.getStdin
  let chunk ← stdin.read 4096
  if chunk.isEmpty then return acc else readStdinAll (acc ++ chunk)

def runCli (args : List String) : IO UInt32 := do
  let (code, outJson) ← match args with
    | [] | ["-"] =>
      let bytes ← readStdinAll ByteArray.empty
      pure (runBytes bytes)
    | path :: _ =>
      try
        let bytes ← IO.FS.readBinFile path
        pure (runBytes bytes)
      catch _ =>
        pure (receiptWithHash invalidRequestResult)
  IO.println (canonicalJsonStr outJson)
  return code

end Cli

def main (args : List String) : IO UInt32 :=
  Cli.runCli args
