/-
  GeodeDiagnostics.Sha256
  Pure core Lean 4 FIPS 180-4 SHA-256 over ByteArray, byte lists, and UTF-8 strings.
  Total, kernel-reducible, zero axioms beyond standard Lean core, zero sorry.
-/

namespace GeodeDiagnostics

private def shaK : Array UInt32 := #[
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2
]

private def rotr32 (x n : UInt32) : UInt32 :=
  (x >>> n) ||| (x <<< (32 - n))

@[inline] private def byteAt (ba : ByteArray) (i : Nat) : UInt8 :=
  if h : i < ba.size then ba[i] else 0

@[inline] private def wordAt (arr : Array UInt32) (i : Nat) : UInt32 :=
  if h : i < arr.size then arr[i] else 0

def hexDigitLower (n : Nat) : Char :=
  if n < 10 then Char.ofNat (48 + n) else Char.ofNat (87 + n)

private def u32HexLower (x : UInt32) : String :=
  String.ofList ([0, 1, 2, 3, 4, 5, 6, 7].map fun i =>
    hexDigitLower (((x >>> UInt32.ofNat ((7 - i) * 4)) &&& 0xF).toNat))

private def padPushZeros : Nat → ByteArray → ByteArray
  | 0, ba => ba
  | n + 1, ba => padPushZeros n (ba.push 0x00)

private def padPushLenAux : Nat → Nat → UInt64 → ByteArray → ByteArray
  | 0, _, _, ba => ba
  | rem + 1, i, bits, ba =>
    let shift := UInt64.ofNat ((7 - i) * 8)
    padPushLenAux rem (i + 1) bits (ba.push (bits >>> shift).toUInt8)

private def shaLoadW : Nat → Nat → Nat → ByteArray → Array UInt32 → Array UInt32
  | 0, _, _, _, w => w
  | rem + 1, base, i, padded, w =>
    let off := base + i * 4
    let word :=
      ((byteAt padded off).toUInt32 <<< 24) |||
      ((byteAt padded (off + 1)).toUInt32 <<< 16) |||
      ((byteAt padded (off + 2)).toUInt32 <<< 8) |||
      (byteAt padded (off + 3)).toUInt32
    shaLoadW rem base (i + 1) padded (w.push word)

private def shaExpandW : Nat → Nat → Array UInt32 → Array UInt32
  | 0, _, w => w
  | rem + 1, i, w =>
    let w15 := wordAt w (i - 15)
    let w2 := wordAt w (i - 2)
    let w16 := wordAt w (i - 16)
    let w7 := wordAt w (i - 7)
    let s0 := rotr32 w15 7 ^^^ rotr32 w15 18 ^^^ (w15 >>> 3)
    let s1 := rotr32 w2 17 ^^^ rotr32 w2 19 ^^^ (w2 >>> 10)
    shaExpandW rem (i + 1) (w.push (w16 + s0 + w7 + s1))

private def shaRounds : Nat → Nat → Array UInt32 →
    UInt32 → UInt32 → UInt32 → UInt32 → UInt32 → UInt32 → UInt32 → UInt32 →
    UInt32 → UInt32 → UInt32 → UInt32 → UInt32 → UInt32 → UInt32 → UInt32 →
    UInt32 × UInt32 × UInt32 × UInt32 × UInt32 × UInt32 × UInt32 × UInt32
  | 0, _, _, a, b, c, d, e, f, g, hh, h0, h1, h2, h3, h4, h5, h6, h7 =>
    (h0 + a, h1 + b, h2 + c, h3 + d, h4 + e, h5 + f, h6 + g, h7 + hh)
  | rem + 1, i, w, a, b, c, d, e, f, g, hh, h0, h1, h2, h3, h4, h5, h6, h7 =>
    let s1 := rotr32 e 6 ^^^ rotr32 e 11 ^^^ rotr32 e 25
    let ch := (e &&& f) ^^^ ((~~~e) &&& g)
    let temp1 := hh + s1 + ch + wordAt shaK i + wordAt w i
    let s0 := rotr32 a 2 ^^^ rotr32 a 13 ^^^ rotr32 a 22
    let maj := (a &&& b) ^^^ (a &&& c) ^^^ (b &&& c)
    let temp2 := s0 + maj
    shaRounds rem (i + 1) w (temp1 + temp2) a b c (d + temp1) e f g
      h0 h1 h2 h3 h4 h5 h6 h7

private def shaBlocks : Nat → Nat → ByteArray →
    UInt32 → UInt32 → UInt32 → UInt32 → UInt32 → UInt32 → UInt32 → UInt32 → String
  | 0, _, _, h0, h1, h2, h3, h4, h5, h6, h7 =>
    u32HexLower h0 ++ u32HexLower h1 ++ u32HexLower h2 ++ u32HexLower h3 ++
    u32HexLower h4 ++ u32HexLower h5 ++ u32HexLower h6 ++ u32HexLower h7
  | rem + 1, bi, padded, h0, h1, h2, h3, h4, h5, h6, h7 =>
    let w0 := shaLoadW 16 (bi * 64) 0 padded (Array.mkEmpty 64)
    let w := shaExpandW 48 16 w0
    let (n0, n1, n2, n3, n4, n5, n6, n7) :=
      shaRounds 64 0 w h0 h1 h2 h3 h4 h5 h6 h7 h0 h1 h2 h3 h4 h5 h6 h7
    shaBlocks rem (bi + 1) padded n0 n1 n2 n3 n4 n5 n6 n7

/-- Compute FIPS 180-4 SHA-256 digest (64 lowercase hex characters) of a `ByteArray`. -/
def sha256ByteArray (data : ByteArray) : String :=
  let origBits : UInt64 := data.size.toUInt64 * 8
  let rem := (data.size + 1) % 64
  let zeros := if rem <= 56 then 56 - rem else 120 - rem
  let padded := padPushLenAux 8 0 origBits (padPushZeros zeros (data.push 0x80))
  shaBlocks (padded.size / 64) 0 padded
    0x6a09e667 0xbb67ae85 0x3c6ef372 0xa54ff53a
    0x510e527f 0x9b05688c 0x1f83d9ab 0x5be0cd19

/-- Compute FIPS 180-4 SHA-256 digest of a byte list. -/
def sha256Bytes (bs : List UInt8) : String :=
  sha256ByteArray (ByteArray.mk bs.toArray)

/-- Compute FIPS 180-4 SHA-256 digest of a UTF-8 string. -/
def sha256Str (s : String) : String :=
  sha256ByteArray s.toUTF8

end GeodeDiagnostics
