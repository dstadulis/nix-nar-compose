-- SPDX-License-Identifier: MIT

/-!
# Pure Lean 4 FIPS 180-4 SHA-256 Implementation

A zero-dependency, total, kernel-reducible implementation of SHA-256 in pure Lean 4.
To guarantee transparency ("nothing-up-my-sleeve"), both the 8 initial hash values and
the 64 round constants are derived directly from the first 64 prime numbers via exact
integer square-root and cube-root bisection, and the full compression pipeline is
kernel-verified (`decide`) against the official NIST FIPS 180-4 test vectors.
-/

namespace NarDistributed.Sha256

/-! ## Section 1: Prime-Derived FIPS 180-4 Constants -/

/-- The first 64 prime numbers (`p_1 = 2` through `p_64 = 311`). -/
def first64Primes : List Nat :=
  [ 2, 3, 5, 7, 11, 13, 17, 19
  , 23, 29, 31, 37, 41, 43, 47, 53
  , 59, 61, 67, 71, 73, 79, 83, 89
  , 97, 101, 103, 107, 109, 113, 127, 131
  , 137, 139, 149, 151, 157, 163, 167, 173
  , 179, 181, 191, 193, 197, 199, 211, 223
  , 227, 229, 233, 239, 241, 251, 257, 263
  , 269, 271, 277, 281, 283, 293, 307, 311 ]

private def isPrimeNat (n : Nat) : Bool :=
  if n < 2 then false
  else
    let rec go (d fuel : Nat) : Bool :=
      match fuel with
      | 0 => true
      | fuel' + 1 =>
        if d * d > n then true
        else if n % d == 0 then false
        else go (d + 1) fuel'
    go 2 20

/-- Kernel check that all 64 seed numbers are prime and strictly increasing. -/
theorem first64Primes_valid :
    first64Primes.length = 64 ∧
    first64Primes.all isPrimeNat = true ∧
    first64Primes.Pairwise (· < ·) := by
  decide

/-- Exact floor integer square root via 35-step bisection on `[0, 2^35)`. -/
private def bisectSqrt (n : Nat) : Nat → Nat → Nat → Nat
  | 0, lo, _ => lo
  | fuel + 1, lo, hi =>
    let mid := (lo + hi) >>> 1
    if mid * mid ≤ n then
      bisectSqrt n fuel mid hi
    else
      bisectSqrt n fuel lo mid

/-- Exact floor integer cube root via 35-step bisection on `[0, 2^35)`. -/
private def bisectCbrt (n : Nat) : Nat → Nat → Nat → Nat
  | 0, lo, _ => lo
  | fuel + 1, lo, hi =>
    let mid := (lo + hi) >>> 1
    if mid * mid * mid ≤ n then
      bisectCbrt n fuel mid hi
    else
      bisectCbrt n fuel lo mid

/-- First 32 bits of the fractional part of `√p` for prime `p ≤ 19`. -/
private def fracSqrt32 (p : Nat) : UInt32 :=
  UInt32.ofNat (bisectSqrt (p <<< 64) 35 0 (1 <<< 35))

/-- First 32 bits of the fractional part of `∛p` for prime `p ≤ 311`. -/
private def fracCbrt32 (p : Nat) : UInt32 :=
  UInt32.ofNat (bisectCbrt (p <<< 96) 35 0 (1 <<< 35))

/-- 8-word internal SHA-256 chaining state. -/
structure HashState where
  h0 : UInt32
  h1 : UInt32
  h2 : UInt32
  h3 : UInt32
  h4 : UInt32
  h5 : UInt32
  h6 : UInt32
  h7 : UInt32
  deriving DecidableEq, Repr

/-- Official FIPS 180-4 initial hash value `H^(0)` derived from the first 8 primes. -/
def initialState : HashState :=
  { h0 := fracSqrt32 2
  , h1 := fracSqrt32 3
  , h2 := fracSqrt32 5
  , h3 := fracSqrt32 7
  , h4 := fracSqrt32 11
  , h5 := fracSqrt32 13
  , h6 := fracSqrt32 17
  , h7 := fracSqrt32 19 }

/-- Official FIPS 180-4 64 round constants `K_0 .. K_63` derived from the first 64 primes. -/
def roundConstants : List UInt32 :=
  first64Primes.map fracCbrt32

/-! ## Section 2: Bitwise Primitives & Byte Encoding -/

@[inline] private def rotr32 (x n : UInt32) : UInt32 :=
  (x >>> n) ||| (x <<< (32 - n))

@[inline] private def ch (x y z : UInt32) : UInt32 :=
  (x &&& y) ^^^ ((~~~x) &&& z)

@[inline] private def maj (x y z : UInt32) : UInt32 :=
  (x &&& y) ^^^ (x &&& z) ^^^ (y &&& z)

@[inline] private def bigSigma0 (x : UInt32) : UInt32 :=
  rotr32 x 2 ^^^ rotr32 x 13 ^^^ rotr32 x 22

@[inline] private def bigSigma1 (x : UInt32) : UInt32 :=
  rotr32 x 6 ^^^ rotr32 x 11 ^^^ rotr32 x 25

@[inline] private def smallSigma0 (x : UInt32) : UInt32 :=
  rotr32 x 7 ^^^ rotr32 x 18 ^^^ (x >>> 3)

@[inline] private def smallSigma1 (x : UInt32) : UInt32 :=
  rotr32 x 17 ^^^ rotr32 x 19 ^^^ (x >>> 10)

/-- Big-endian 4-byte encoding of a 32-bit word. -/
def u32be (w : UInt32) : List UInt8 :=
  [ (w >>> 24).toUInt8
  , (w >>> 16).toUInt8
  , (w >>> 8).toUInt8
  , w.toUInt8 ]

/-- Big-endian 8-byte encoding of a natural number (mod `2^64`). -/
def u64be (n : Nat) : List UInt8 :=
  [ UInt8.ofNat (n >>> 56)
  , UInt8.ofNat (n >>> 48)
  , UInt8.ofNat (n >>> 40)
  , UInt8.ofNat (n >>> 32)
  , UInt8.ofNat (n >>> 24)
  , UInt8.ofNat (n >>> 16)
  , UInt8.ofNat (n >>> 8)
  , UInt8.ofNat n ]

theorem u32be_length (w : UInt32) : (u32be w).length = 4 := rfl

theorem u64be_length (n : Nat) : (u64be n).length = 8 := rfl

@[inline] private def beBytesToU32 (b0 b1 b2 b3 : UInt8) : UInt32 :=
  (b0.toUInt32 <<< 24) ||| (b1.toUInt32 <<< 16) ||| (b2.toUInt32 <<< 8) ||| b3.toUInt32

/-! ## Section 3: FIPS 180-4 Message Padding -/

/-- Number of zero bytes required between the `0x80` terminator and the 8-byte bit length. -/
def padZeroCount (len : Nat) : Nat :=
  (119 - (len % 64)) % 64

/-- FIPS 180-4 message padding: `msg || 0x80 || 0x00^k || u64be(8 * msg.length)`. -/
def padMessage (msg : List UInt8) : List UInt8 :=
  msg ++ (0x80 : UInt8) :: List.replicate (padZeroCount msg.length) 0 ++ u64be (8 * msg.length)

theorem padMessage_length_mod64 (msg : List UInt8) :
    (padMessage msg).length % 64 = 0 := by
  simp only [padMessage, padZeroCount, u64be, List.length_append, List.length_cons,
    List.length_replicate, List.length_nil]
  omega

/-! ## Section 4: 16-Word Rolling Message Schedule & Compression -/

/-- Rolling 16-word schedule window avoiding any dynamic indexing or bounds checks. -/
private structure ScheduleWindow where
  w0  : UInt32
  w1  : UInt32
  w2  : UInt32
  w3  : UInt32
  w4  : UInt32
  w5  : UInt32
  w6  : UInt32
  w7  : UInt32
  w8  : UInt32
  w9  : UInt32
  w10 : UInt32
  w11 : UInt32
  w12 : UInt32
  w13 : UInt32
  w14 : UInt32
  w15 : UInt32

private def parseWord : List UInt8 → UInt32 × List UInt8
  | b0 :: b1 :: b2 :: b3 :: rest => (beBytesToU32 b0 b1 b2 b3, rest)
  | _ => (0, [])

private def parseBlock (bs : List UInt8) : ScheduleWindow × List UInt8 :=
  let (w0,  bs) := parseWord bs
  let (w1,  bs) := parseWord bs
  let (w2,  bs) := parseWord bs
  let (w3,  bs) := parseWord bs
  let (w4,  bs) := parseWord bs
  let (w5,  bs) := parseWord bs
  let (w6,  bs) := parseWord bs
  let (w7,  bs) := parseWord bs
  let (w8,  bs) := parseWord bs
  let (w9,  bs) := parseWord bs
  let (w10, bs) := parseWord bs
  let (w11, bs) := parseWord bs
  let (w12, bs) := parseWord bs
  let (w13, bs) := parseWord bs
  let (w14, bs) := parseWord bs
  let (w15, bs) := parseWord bs
  ({ w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15 }, bs)

private def expandTail : Nat → ScheduleWindow → List UInt32 → List UInt32
  | 0, _, acc => acc.reverse
  | fuel + 1, win, acc =>
    let wNext := smallSigma1 win.w14 + win.w9 + smallSigma0 win.w1 + win.w0
    let win' : ScheduleWindow :=
      { w0 := win.w1,  w1 := win.w2,  w2 := win.w3,  w3 := win.w4
      , w4 := win.w5,  w5 := win.w6,  w6 := win.w7,  w7 := win.w8
      , w8 := win.w9,  w9 := win.w10, w10 := win.w11, w11 := win.w12
      , w12 := win.w13, w13 := win.w14, w14 := win.w15, w15 := wNext }
    expandTail fuel win' (wNext :: acc)

private def expandSchedule (win : ScheduleWindow) : List UInt32 :=
  let first16 :=
    [ win.w0,  win.w1,  win.w2,  win.w3
    , win.w4,  win.w5,  win.w6,  win.w7
    , win.w8,  win.w9,  win.w10, win.w11
    , win.w12, win.w13, win.w14, win.w15 ]
  first16 ++ expandTail 48 win []

@[inline] private def compressStep (st : HashState) (k w : UInt32) : HashState :=
  let t1 := st.h7 + bigSigma1 st.h4 + ch st.h4 st.h5 st.h6 + k + w
  let t2 := bigSigma0 st.h0 + maj st.h0 st.h1 st.h2
  { h0 := t1 + t2
  , h1 := st.h0
  , h2 := st.h1
  , h3 := st.h2
  , h4 := st.h3 + t1
  , h5 := st.h4
  , h6 := st.h5
  , h7 := st.h6 }

private def runRounds : HashState → List UInt32 → List UInt32 → HashState
  | st, k :: ks, w :: ws => runRounds (compressStep st k w) ks ws
  | st, _, _ => st

private def compressBlock (st : HashState) (win : ScheduleWindow) : HashState :=
  let fin := runRounds st roundConstants (expandSchedule win)
  { h0 := st.h0 + fin.h0
  , h1 := st.h1 + fin.h1
  , h2 := st.h2 + fin.h2
  , h3 := st.h3 + fin.h3
  , h4 := st.h4 + fin.h4
  , h5 := st.h5 + fin.h5
  , h6 := st.h6 + fin.h6
  , h7 := st.h7 + fin.h7 }

private def processBlocks : Nat → HashState → List UInt8 → HashState
  | 0, st, _ => st
  | blocks + 1, st, bs =>
    let (win, rest) := parseBlock bs
    processBlocks blocks (compressBlock st win) rest

private def stateToBytes (st : HashState) : List UInt8 :=
  u32be st.h0 ++ u32be st.h1 ++ u32be st.h2 ++ u32be st.h3 ++
  u32be st.h4 ++ u32be st.h5 ++ u32be st.h6 ++ u32be st.h7

/-- Compute the 32-byte FIPS 180-4 SHA-256 digest of a byte list. -/
def sha256 (msg : List UInt8) : List UInt8 :=
  let padded := padMessage msg
  let finalState := processBlocks (padded.length / 64) initialState padded
  stateToBytes finalState

/-- Every SHA-256 digest has exact length 32 bytes. -/
theorem sha256_length (msg : List UInt8) : (sha256 msg).length = 32 := by
  simp only [sha256, stateToBytes, u32be, List.length_append, List.length_cons, List.length_nil]

/-! ## Section 5: Hex Formatting & Kernel-Verified NIST Test Vectors -/

private def nibbleHex (n : UInt8) : Char :=
  if n < 10 then Char.ofNat (48 + n.toNat)
  else Char.ofNat (87 + n.toNat)

private def byteHexChars (b : UInt8) : List Char :=
  [nibbleHex (b >>> 4), nibbleHex (b &&& 0x0f)]

/-- Lowercase hexadecimal string representation of a byte list. -/
def toHex (bs : List UInt8) : String :=
  String.ofList (bs.flatMap byteHexChars)

/-- Compute the 64-character lowercase hexadecimal SHA-256 digest of a byte list. -/
def sha256Hex (msg : List UInt8) : String :=
  toHex (sha256 msg)

/-- Pure kernel-reducible ASCII byte conversion for string literals. -/
def asciiBytes (s : String) : List UInt8 :=
  s.toList.map (fun c => UInt8.ofNat c.toNat)

section NistVectors
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

/-- NIST FIPS 180-4 Test Vector 1: empty message `""`. -/
theorem sha256_empty_vec :
    sha256Hex [] =
      "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855" := by
  decide

/-- NIST FIPS 180-4 Test Vector 2: `"abc"`. -/
theorem sha256_abc_vec :
    sha256Hex (asciiBytes "abc") =
      "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad" := by
  decide

/-- NIST FIPS 180-4 Test Vector 3 (two-block boundary, 56 bytes):
    `"abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq"`. -/
theorem sha256_448bit_vec :
    sha256Hex (asciiBytes "abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq") =
      "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1" := by
  decide

end NistVectors

end NarDistributed.Sha256
