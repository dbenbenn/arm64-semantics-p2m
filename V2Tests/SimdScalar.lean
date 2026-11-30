/-
Checks for `Arm64.V2.simdScalar` (AdvSIMD scalar). Run from the repo root:
`lake env lean V2Tests/SimdScalar.lean` (after `lake build Definitions.Def_Arm64V2_SimdScalar`).
Every `#guard` fails the file if it is false. Instruction words were assembled with LLVM 21
`llvm-mc --triple=aarch64 -mattr=+all`; the expected results of section (b) were worked out by hand
from the Arm ARM ASL of each instruction (comments give the arithmetic).
-/
import Definitions.Def_Arm64V2_SimdScalar
import Definitions.Def_Arm64V2_Semantics

open Arm64 Arm64.V2

/-- Decodes in v2 (with this extension), and only through the extension. -/
def viaExt (w : BitVec 32) : Bool :=
  match V2.decode simdScalar w with
  | some (.ext _) => true
  | _ => false

/-! ## (a) Corpus words

All 167 words of `coverage/work/undecodable.hex` that `llvm-objdump` disassembles as an AdvSIMD
scalar instruction (305 occurrences: `ushr`, `sshr`, `shl`, `scvtf`, `add`, `ucvtf`, `fcvtzs`,
`fabd`, `fcvtzu`, `neg`, `ushl`, `cmeq #0`, `cmge #0`). None is left out. -/

def corpusWords : List (BitVec 32) :=
  [0x5e21d800, 0x5e21d821, 0x5e21d9be, 0x5e21d9ce, 0x5e21d9ef, 0x5e21dbdd, 0x5e21dbe0, 0x5e21dbeb,
   0x5e21dbef, 0x5e21dbff, 0x5e61dbfd, 0x5e61dbfe, 0x5ea1b83e, 0x5ea1b9ce, 0x5ea1b9ef, 0x5ea1b9ff,
   0x5ee09bff, 0x5ee1b81f, 0x5ee1bbdf, 0x5ef687ff, 0x5efb87ff, 0x5efe875a, 0x5efe877a, 0x5efe877b,
   0x5efe879c, 0x5efe879d, 0x5efe87b8, 0x5efe87bd, 0x5eff8739, 0x5eff87df, 0x5f4356f4, 0x5f4356f5,
   0x5f4356f7, 0x5f435737, 0x5f435739, 0x5f4357ba, 0x5f4357bc, 0x5f4357bd, 0x5f4357de, 0x5f4357ef,
   0x5f4357fe, 0x5f4357ff, 0x5f6057fe, 0x5f6057ff, 0x5f6f077a, 0x5f6f077b, 0x5f6f07bc, 0x5f73077b,
   0x5f7307ff, 0x5f74077b, 0x5f7407fa, 0x5f7456f7, 0x5f74577b, 0x5f7457bb, 0x5f750779, 0x5f7507b9,
   0x5f7507de, 0x5f7507f7, 0x5f7607de, 0x5f770779, 0x5f77077b, 0x5f7707b6, 0x5f7707b7, 0x5f7707fc,
   0x5f780737, 0x5f7807b5, 0x5f7807fc, 0x5f785508, 0x5f79077a, 0x5f7907ff, 0x5f7a075a, 0x5f7a07ba,
   0x5f7a07de, 0x5f7a07f8, 0x5f7b0779, 0x5f7b07f8, 0x5f7c077b, 0x5f7c07fd, 0x5f7d0778, 0x5f7d07b6,
   0x5f7d07fb, 0x5f7d07fe, 0x5f7e07dd, 0x5f7f075a, 0x5f7f077b, 0x5f7f07ba, 0x5f7f07bb, 0x5f7f07f9,
   0x7e61d9ce, 0x7e61d9ef, 0x7e61d9ff, 0x7e61dba1, 0x7e61dbc0, 0x7e61dbc1, 0x7e61dbdd, 0x7e61dbfe,
   0x7e61dbff, 0x7ee08bff, 0x7ee0bbde, 0x7ee0bbff, 0x7ee1b81f, 0x7ee1bbde, 0x7ee1bbfe, 0x7ee9d7ff,
   0x7eecd7e8, 0x7eefd7fe, 0x7eff47df, 0x7f4507bd, 0x7f48079f, 0x7f4807b5, 0x7f4807f7, 0x7f4807fb,
   0x7f50079e, 0x7f5007b6, 0x7f5007f4, 0x7f5007fb, 0x7f5007ff, 0x7f580798, 0x7f5807b7, 0x7f5807fa,
   0x7f5807fc, 0x7f6004a5, 0x7f600671, 0x7f6006b3, 0x7f600738, 0x7f600799, 0x7f6007b8, 0x7f6007ee,
   0x7f6007f3, 0x7f6007f6, 0x7f6007fd, 0x7f6007fe, 0x7f6007ff, 0x7f6805de, 0x7f6805fb, 0x7f68079a,
   0x7f6807b9, 0x7f6807bb, 0x7f6807dd, 0x7f6807f8, 0x7f6807fa, 0x7f6807fd, 0x7f6807ff, 0x7f7005dd,
   0x7f7005fa, 0x7f700701, 0x7f70079b, 0x7f7007ba, 0x7f7007dc, 0x7f7007f7, 0x7f7007f9, 0x7f7007fb,
   0x7f780421, 0x7f78043f, 0x7f7805dc, 0x7f7805fe, 0x7f78075c, 0x7f78077e, 0x7f780794, 0x7f7807b9,
   0x7f7807bb, 0x7f7807db, 0x7f7807f6, 0x7f7807f8, 0x7f7807fa, 0x7f7807fd, 0x7f7c07ff]

#guard corpusWords.length == 167
#guard corpusWords.all (fun w => (Arm64.decode w).isNone)
#guard corpusWords.all viaExt

/-! ## Whole-class decode checks

Every word of the five classes with `Rd = 1`, `Rn = 2`, `Rm = 3`: shift by immediate
(2 × 128 × 32), three same (2 × 4 × 32), two-register misc (2 × 4 × 32), pairwise (2 × 4 × 32),
three different (2 × 4 × 16): 9088 words, in the order of the generator that produced the
LLVM reference numbers below. -/

def classWords : List (BitVec 32) := Id.run do
  let mut out : List (BitVec 32) := []
  let base := (0b01 <<< 30) ||| (2 <<< 5) ||| 1
  for u in [0, 1] do
    for ih in List.range 128 do
      for op in List.range 32 do
        out := (BitVec.ofNat 32 (base ||| (u <<< 29) ||| (0b111110 <<< 23) ||| (ih <<< 16) |||
          (op <<< 11) ||| (1 <<< 10))) :: out
    for size in List.range 4 do
      for op in List.range 32 do
        out := (BitVec.ofNat 32 (base ||| (u <<< 29) ||| (0b11110 <<< 24) ||| (size <<< 22) |||
          (1 <<< 21) ||| (3 <<< 16) ||| (op <<< 11) ||| (1 <<< 10))) :: out
        out := (BitVec.ofNat 32 (base ||| (u <<< 29) ||| (0b11110 <<< 24) ||| (size <<< 22) |||
          (0b10000 <<< 17) ||| (op <<< 12) ||| (0b10 <<< 10))) :: out
        out := (BitVec.ofNat 32 (base ||| (u <<< 29) ||| (0b11110 <<< 24) ||| (size <<< 22) |||
          (0b11000 <<< 17) ||| (op <<< 12) ||| (0b10 <<< 10))) :: out
      for op in List.range 16 do
        out := (BitVec.ofNat 32 (base ||| (u <<< 29) ||| (0b11110 <<< 24) ||| (size <<< 22) |||
          (1 <<< 21) ||| (3 <<< 16) ||| (op <<< 12))) :: out
  return out.reverse

def decoded : List (BitVec 32) := classWords.filter (fun w => (SimdScalar.decode w).isSome)

#guard classWords.length == 9088
-- LLVM 21 (`llvm-mc --disassemble -mattr=+all`) accepts 2009 of the 9088 words. Leaving out the
-- 69 half-precision forms (`scvtf`/`ucvtf`/`fcvtzs`/`fcvtzu h1, h2, #fbits`, `faddp`/`fmaxp`/
-- `fmaxnmp`/`fminp`/`fminnmp h1, v2.2h`) and `addp d1, v2.2d` (v1) leaves 1939 words, with these
-- sums of word values and of their squares mod 2^61 - 1. The extension decodes exactly those.
#guard decoded.length == 1939
#guard (decoded.map BitVec.toNat).foldl (· + ·) 0 == 3699425655891
#guard (decoded.map (fun w => w.toNat * w.toNat)).foldl (· + ·) 0 % (2 ^ 61 - 1) ==
  283491576660405571
-- The extension never decodes a word v1 decodes; in these classes v1 decodes only `addp d1, v2.2d`.
#guard classWords.all (fun w => !((Arm64.decode w).isSome && (SimdScalar.decode w).isSome))
#guard classWords.filter (fun w => (Arm64.decode w).isSome) == [0x5ef1b841#32]
-- Scalar copy: `dup s1, v2.s[1]` / `mov` alias is v1's; the extension decodes nothing there.
#guard (Arm64.decode 0x5e0c0441).isSome && (SimdScalar.decode 0x5e0c0441).isNone
-- Neighbouring classes are not decoded: scalar by element (`fmul s1, s2, v3.s[0]`), three same
-- FP16 (`fabd h1, h2, h3`), three same extra (`sqrdmlah s1, s2, s3`), SHA (`sha1h s1, s2`),
-- vector `shl v1.2d, v2.2d, #56`.
#guard [0x5f839041#32, 0x7ec31441#32, 0x7e838441#32, 0x5e280841#32, 0x4f785441#32].all
  (fun w => (SimdScalar.decode w).isNone)

/-! ## (b) Known-answer checks -/

/-- Background pattern for every register: the bits a scalar instruction must ignore (above
element 0 of a source) and must clear (above element 0 of the destination). -/
def J : BitVec 128 := 0xa5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5

/-- `J` with its low `esize` bits replaced by `x`. -/
def put (esize : Nat) (x : Nat) : BitVec 128 :=
  (J &&& ~~~((1#128 <<< esize) - 1#128)) ||| BitVec.ofNat 128 (x % 2 ^ esize)

def s0 : State := Id.run do
  let mut s : State := { pc := 0x400000 }
  for r in List.range 32 do
    s := s.writeVReg128 (BitVec.ofNat 5 r) J
  return s

def run (w : BitVec 32) (s : State) : State :=
  match SimdScalar.decode w with
  | some i => simdScalar.exec i s
  | none => s.setStatus (.Exception "test: does not decode")

/-- Run `w` with `V1`, `V2`, `V3` given; result `(V1, FPSR)`, or `(0, 0xdead)` if the run does not
continue normally at `pc + 4` with the other registers unchanged. -/
def r (w : BitVec 32) (v1 v2 v3 : BitVec 128) : BitVec 128 × BitVec 32 :=
  let s := ((s0.writeVReg128 1 v1).writeVReg128 2 v2).writeVReg128 3 v3
  let t := run w s
  let othersSame := (List.range 32).all fun k => k == 1 ||
    t.readVReg128 (BitVec.ofNat 5 k) == s.readVReg128 (BitVec.ofNat 5 k)
  if t.status == .Running && t.pc == 0x400004 && othersSame then (t.readVReg128 1, t.fpsr)
  else (0, 0xdead)

def QC : BitVec 32 := 0x08000000
def IOC : BitVec 32 := 0x01
def DZC : BitVec 32 := 0x02
def OFC : BitVec 32 := 0x04
def IXC : BitVec 32 := 0x10
def ones (n : Nat) : BitVec 128 := (1#128 <<< n) - 1#128

-- `shl d8, d8, #56` (corpus, OpenSSL AES-GCM): `LSL(0x0123456789abcdef, 56)`; upper half cleared.
#guard (run 0x5f785508 (s0.writeVReg128 8 (put 64 0x0123456789abcdef))).readVReg128 8 ==
  0xef00000000000000
#guard (run 0x5f785508 (s0.writeVReg128 8 (put 64 0x0123456789abcdef))).pc == 0x400004

-- Shift right, 64-bit only: `shift = 128 - UInt(immh:immb)`.
-- `ushr d1, d2, #8`: 0x8000000000000001 >> 8 (logical).
#guard r 0x7f780441 0 (put 64 0x8000000000000001) 0 == (0x0080000000000000, 0)
-- `sshr d1, d2, #8`: arithmetic.
#guard r 0x5f780441 0 (put 64 0x8000000000000001) 0 == (0xff80000000000000, 0)
-- `sshr d1, d2, #64`: `RShr(SInt, 64)` is -1 for a negative element, 0 otherwise.
#guard r 0x5f400441 0 (put 64 0x8000000000000001) 0 == (ones 64, 0)
#guard r 0x5f400441 0 (put 64 0x7fffffffffffffff) 0 == (0, 0)
-- `ushr d1, d2, #64` is 0.
#guard r 0x7f400441 0 (put 64 0xffffffffffffffff) 0 == (0, 0)
-- `ssra d1, d2, #1`: 5 + (-4 >> 1) = 3.
#guard r 0x5f7f1441 (put 64 5) (put 64 0xfffffffffffffffc) 0 == (3, 0)
-- `urshr d1, d2, #4`: (0x18 + 8) >> 4 = 2, (0x17 + 8) >> 4 = 1.
#guard r 0x7f7c2441 0 (put 64 0x18) 0 == (2, 0)
#guard r 0x7f7c2441 0 (put 64 0x17) 0 == (1, 0)
-- `urshr d1, d2, #64`: (2^63 + 2^63) >> 64 = 1; `srshr d1, d2, #64`: (-2^63 + 2^63) >> 64 = 0.
#guard r 0x7f402441 0 (put 64 0x8000000000000000) 0 == (1, 0)
#guard r 0x5f402441 0 (put 64 0x8000000000000000) 0 == (0, 0)
-- `sri d1, d2, #8`: `(d AND NOT 0x00ff..ff) OR (n >> 8)`.
#guard r 0x7f784441 (put 64 0x1122334455667788) (put 64 0xaabbccddeeff0011) 0 ==
  (0x11aabbccddeeff00, 0)
-- `sli d1, d2, #8`: `(d AND 0xff) OR (n << 8)`.
#guard r 0x7f485441 (put 64 0x1122334455667788) (put 64 0xaabbccddeeff0011) 0 ==
  (0xbbccddeeff001188, 0)

-- Saturating shifts, every element size; `QC` on saturation.
-- `sqshl b1, b2, #1`: 64 * 2 = 128 > 127.
#guard r 0x5f097441 0 (put 8 0x40) 0 == (0x7f, QC)
-- `uqshl h1, h2, #4`: 0x0fff << 4 = 0xfff0 fits; 0x1000 << 4 saturates to 0xffff.
#guard r 0x7f147441 0 (put 16 0x0fff) 0 == (0xfff0, 0)
#guard r 0x7f147441 0 (put 16 0x1000) 0 == (0xffff, QC)
-- `sqshlu s1, s2, #1`: -1 * 2 = -2 saturates to 0; 0x40000000 * 2 = 0x80000000 fits unsigned.
#guard r 0x7f216441 0 (put 32 0xffffffff) 0 == (0, QC)
#guard r 0x7f216441 0 (put 32 0x40000000) 0 == (0x80000000, 0)
-- `sqshrn b1, h2, #4`: 2048 >> 4 = 128 > 127; -2048 >> 4 = -128 fits.
#guard r 0x5f0c9441 0 (put 16 0x0800) 0 == (0x7f, QC)
#guard r 0x5f0c9441 0 (put 16 0xf800) 0 == (0x80, 0)
-- `sqrshrun h1, s2, #16`: (0x18000 + 0x8000) >> 16 = 2; a negative element saturates to 0.
#guard r 0x7f108c41 0 (put 32 0x00018000) 0 == (2, 0)
#guard r 0x7f108c41 0 (put 32 0x80000000) 0 == (0, QC)
-- `uqrshrn b1, h2, #1`: (511 + 1) >> 1 = 256 > 255; (510 + 1) >> 1 = 255.
#guard r 0x7f0f9c41 0 (put 16 0x01ff) 0 == (0xff, QC)
#guard r 0x7f0f9c41 0 (put 16 0x01fe) 0 == (0xff, 0)

-- Fixed-point conversions: `fracbits = 2 * esize - UInt(immh:immb)`.
-- `scvtf d1, d2, #1`: 3 / 2 = 1.5; -1 / 2 = -0.5.
#guard r 0x5f7fe441 0 (put 64 3) 0 == (0x3ff8000000000000, 0)
#guard r 0x5f7fe441 0 (put 64 0xffffffffffffffff) 0 == (0xbfe0000000000000, 0)
-- `ucvtf s1, s2, #32`: 2^31 / 2^32 = 0.5.
#guard r 0x7f20e441 0 (put 32 0x80000000) 0 == (0x3f000000, 0)
-- `fcvtzs s1, s2, #1`: 1.75 * 2 = 3.5, toward zero 3, inexact.
#guard r 0x5f3ffc41 0 (put 32 0x3fe00000) 0 == (3, IXC)
-- `fcvtzu d1, d2, #64`: 0.5 * 2^64 = 2^63; 1.0 * 2^64 saturates, InvalidOp.
#guard r 0x7f40fc41 0 (put 64 0x3fe0000000000000) 0 == (0x8000000000000000, 0)
#guard r 0x7f40fc41 0 (put 64 0x3ff0000000000000) 0 == (ones 64, IOC)

-- Three same, integer.
-- `add d1, d2, d3` / `sub d1, d2, d3`: modulo 2^64.
#guard r 0x5ee38441 0 (put 64 0xffffffffffffffff) (put 64 2) == (1, 0)
#guard r 0x7ee38441 0 (put 64 1) (put 64 2) == (ones 64, 0)
-- `cmge d1, d2, d3` (signed -1 >= 1: false) / `cmhs` (unsigned: true).
#guard r 0x5ee33c41 0 (put 64 0xffffffffffffffff) (put 64 1) == (0, 0)
#guard r 0x7ee33c41 0 (put 64 0xffffffffffffffff) (put 64 1) == (ones 64, 0)
-- `cmgt` (signed -1 > 1: false) / `cmhi` (unsigned: true) / `cmeq`.
#guard r 0x5ee33441 0 (put 64 0xffffffffffffffff) (put 64 1) == (0, 0)
#guard r 0x7ee33441 0 (put 64 0xffffffffffffffff) (put 64 1) == (ones 64, 0)
#guard r 0x7ee38c41 0 (put 64 7) (put 64 7) == (ones 64, 0)
-- `cmtst d1, d2, d3`: 0xf0 AND 0x0f = 0; 0x18 AND 0x10 != 0.
#guard r 0x5ee38c41 0 (put 64 0xf0) (put 64 0x0f) == (0, 0)
#guard r 0x5ee38c41 0 (put 64 0x18) (put 64 0x10) == (ones 64, 0)
-- `ushl`/`sshl d1, d2, d3`: only `element2<7:0>` counts (0x0aff: shift -1).
#guard r 0x7ee34441 0 (put 64 0x8000000000000000) (put 64 0x0aff) == (0x4000000000000000, 0)
#guard r 0x5ee34441 0 (put 64 0x8000000000000000) (put 64 0x0aff) == (0xc000000000000000, 0)
-- shift 64 gives 0; shift -64 gives the sign (sshl) or 0 (ushl); `ushl` by 63.
#guard r 0x5ee34441 0 (put 64 0x8000000000000000) (put 64 0x40) == (0, 0)
#guard r 0x5ee34441 0 (put 64 0x8000000000000000) (put 64 0xc0) == (ones 64, 0)
#guard r 0x7ee34441 0 (put 64 0x8000000000000000) (put 64 0xc0) == (0, 0)
#guard r 0x7ee34441 0 (put 64 1) (put 64 0x3f) == (0x8000000000000000, 0)
-- `srshl d1, d2, d3`: 5 shifted by -1 with rounding: (5 + 1) >> 1 = 3.
#guard r 0x5ee35441 0 (put 64 5) (put 64 0xff) == (3, 0)
-- `sqrshl h1, h2, h3`: 0x4000 << 1 = 0x8000 > 0x7fff; (-3 + 2) >> 2 = -1.
#guard r 0x5e635c41 0 (put 16 0x4000) (put 16 1) == (0x7fff, QC)
#guard r 0x5e635c41 0 (put 16 0xfffd) (put 16 0xfe) == (0xffff, 0)
-- `uqshl b1, b2, b3`: 0x81 << 1 saturates; 0x81 >> 1 = 0x40.
#guard r 0x7e234c41 0 (put 8 0x81) (put 8 1) == (0xff, QC)
#guard r 0x7e234c41 0 (put 8 0x81) (put 8 0xff) == (0x40, 0)
-- `sqadd s1, s2, s3`: 0x7fffffff + 1 saturates. `uqsub b1, b2, b3`: 1 - 2 saturates to 0.
#guard r 0x5ea30c41 0 (put 32 0x7fffffff) (put 32 1) == (0x7fffffff, QC)
#guard r 0x7e232c41 0 (put 8 1) (put 8 2) == (0, QC)
-- `sqdmulh h1, h2, h3`: (2 * -2^15 * -2^15) >> 16 = 2^15 > 0x7fff.
#guard r 0x5e63b441 0 (put 16 0x8000) (put 16 0x8000) == (0x7fff, QC)
-- `sqrdmulh s1, s2, s3`: (2 * 2^30 * 2^30 + 2^31) >> 32 = 2^29.
#guard r 0x7ea3b441 0 (put 32 0x40000000) (put 32 0x40000000) == (0x20000000, 0)

-- Three different.
-- `sqdmull s1, h2, h3`: 2 * -2^15 * -2^15 = 2^31 saturates; 2 * 3 * -2 = -12.
#guard r 0x5e63d041 0 (put 16 0x8000) (put 16 0x8000) == (0x7fffffff, QC)
#guard r 0x5e63d041 0 (put 16 3) (put 16 0xfffe) == (0xfffffff4, 0)
-- `sqdmlal d1, s2, s3`: 10 + 2 * 3 * 4 = 34.
#guard r 0x5ea39041 (put 64 10) (put 32 3) (put 32 4) == (34, 0)
-- `sqdmlsl s1, h2, h3`: -2^31 - 2 saturates.
#guard r 0x5e63b041 (put 32 0x80000000) (put 16 1) (put 16 1) == (0x80000000, QC)

-- Two-register misc, integer.
-- `neg d1, d2`: -1; -(-2^63) wraps to -2^63.
#guard r 0x7ee0b841 0 (put 64 1) 0 == (ones 64, 0)
#guard r 0x7ee0b841 0 (put 64 0x8000000000000000) 0 == (0x8000000000000000, 0)
-- `abs d1, d2`: |-5| = 5.
#guard r 0x5ee0b841 0 (put 64 0xfffffffffffffffb) 0 == (5, 0)
-- `cmeq d1, d2, #0`, `cmge d1, d2, #0`.
#guard r 0x5ee09841 0 (put 64 0) 0 == (ones 64, 0)
#guard r 0x5ee09841 0 (put 64 1) 0 == (0, 0)
#guard r 0x7ee08841 0 (put 64 0x8000000000000000) 0 == (0, 0)
#guard r 0x7ee08841 0 (put 64 0) 0 == (ones 64, 0)
-- `sqabs b1, b2`: |-128| saturates. `sqneg h1, h2`: -(-2^15) saturates; -5.
#guard r 0x5e207841 0 (put 8 0x80) 0 == (0x7f, QC)
#guard r 0x7e607841 0 (put 16 0x8000) 0 == (0x7fff, QC)
#guard r 0x7e607841 0 (put 16 5) 0 == (0xfffb, 0)
-- `suqadd b1, b2`: SInt(d) + UInt(n): 127 + 1 saturates; -128 + 255 = 127 does not.
#guard r 0x5e203841 (put 8 0x7f) (put 8 1) 0 == (0x7f, QC)
#guard r 0x5e203841 (put 8 0x80) (put 8 0xff) 0 == (0x7f, 0)
-- `usqadd b1, b2`: UInt(d) + SInt(n): 1 - 1 = 0; 1 - 2 saturates to 0.
#guard r 0x7e203841 (put 8 1) (put 8 0xff) 0 == (0, 0)
#guard r 0x7e203841 (put 8 1) (put 8 0xfe) 0 == (0, QC)
-- `sqxtn b1, h2`: 256 saturates. `uqxtn h1, s2`: 0x12345 saturates. `sqxtun s1, d2`: -1 → 0;
-- 0x80000000 fits.
#guard r 0x5e214841 0 (put 16 0x0100) 0 == (0x7f, QC)
#guard r 0x7e614841 0 (put 32 0x00012345) 0 == (0xffff, QC)
#guard r 0x7ea12841 0 (put 64 0xffffffffffffffff) 0 == (0, QC)
#guard r 0x7ea12841 0 (put 64 0x80000000) 0 == (0x80000000, 0)

-- Two-register misc, floating point.
-- `fcvtxn s1, d2` (round to odd): 1 + 2^-52 → 1.0f with the last bit set, inexact; 1.0 exact;
-- the largest double gives the largest float (overflow, inexact).
#guard r 0x7e616841 0 (put 64 0x3ff0000000000001) 0 == (0x3f800001, IXC)
#guard r 0x7e616841 0 (put 64 0x3ff0000000000000) 0 == (0x3f800000, 0)
#guard r 0x7e616841 0 (put 64 0x7fefffffffffffff) 0 == (0x7f7fffff, OFC ||| IXC)
-- `fcvtns`/`fcvtas s1, s2` of 2.5: 2 (ties to even) / 3 (ties away); `fcvtms` of -2.5: -3;
-- `fcvtps` of 2.25: 3. All inexact.
#guard r 0x5e21a841 0 (put 32 0x40200000) 0 == (2, IXC)
#guard r 0x5e21c841 0 (put 32 0x40200000) 0 == (3, IXC)
#guard r 0x5e21b841 0 (put 32 0xc0200000) 0 == (0xfffffffd, IXC)
#guard r 0x5ea1a841 0 (put 32 0x40100000) 0 == (3, IXC)
-- `fcvtzu d1, d2` of -1.0: 0, InvalidOp. `fcvtzs d1, d2` of NaN: 0, InvalidOp; of 2^63: saturates.
#guard r 0x7ee1b841 0 (put 64 0xbff0000000000000) 0 == (0, IOC)
#guard r 0x5ee1b841 0 (put 64 0x7ff8000000000000) 0 == (0, IOC)
#guard r 0x5ee1b841 0 (put 64 0x43e0000000000000) 0 == (0x7fffffffffffffff, IOC)
-- `scvtf d1, d2` of -1: -1.0. `ucvtf s1, s2` of 2^32 - 1: rounds to 2^32, inexact.
#guard r 0x5e61d841 0 (put 64 0xffffffffffffffff) 0 == (0xbff0000000000000, 0)
#guard r 0x7e21d841 0 (put 32 0xffffffff) 0 == (0x4f800000, IXC)
-- Compare with zero: `fcmeq d1, d2, #0.0` of -0.0 is true; `fcmge s1, s2, #0.0` of a quiet NaN is
-- false and signals InvalidOp, of 1.0 true (32-bit mask); `fcmlt d1, d2, #0.0` of -1.0 true;
-- `fcmle s1, s2, #0.0` (`FPCompareGE(0, x)`) of a quiet NaN false with InvalidOp.
#guard r 0x5ee0d841 0 (put 64 0x8000000000000000) 0 == (ones 64, 0)
#guard r 0x7ea0c841 0 (put 32 0x7fc00000) 0 == (0, IOC)
#guard r 0x7ea0c841 0 (put 32 0x3f800000) 0 == (ones 32, 0)
#guard r 0x5ee0e841 0 (put 64 0xbff0000000000000) 0 == (ones 64, 0)
#guard r 0x7ea0d841 0 (put 32 0x7fc00000) 0 == (0, IOC)
-- `frecpe s1, s2` (`FPRecipEstimate`): 1.0: scaled 256, `RecipEstimate` = (2^19 / 513 + 1) / 2 = 511,
-- exponent 253 - 127 = 126: 0x3f7f8000. 2.0: exponent 125. 0: +Inf, DivideByZero. 2^-149
-- (< 2^-128): Inf, Overflow + Inexact. -Inf: -0. 2^-127 (fraction<51> = 1): exponent 253.
-- 2^-128 (fraction<51> = 0: exp = -1): exponent 254. 2^126: result exponent 0 (subnormal
-- 0x007fc000). 2^127: result exponent -1 (0x003fe000).
#guard r 0x5ea1d841 0 (put 32 0x3f800000) 0 == (0x3f7f8000, 0)
#guard r 0x5ea1d841 0 (put 32 0x40000000) 0 == (0x3eff8000, 0)
#guard r 0x5ea1d841 0 (put 32 0x00000000) 0 == (0x7f800000, DZC)
#guard r 0x5ea1d841 0 (put 32 0x00000001) 0 == (0x7f800000, OFC ||| IXC)
#guard r 0x5ea1d841 0 (put 32 0xff800000) 0 == (0x80000000, 0)
#guard r 0x5ea1d841 0 (put 32 0x00400000) 0 == (0x7eff8000, 0)
#guard r 0x5ea1d841 0 (put 32 0x00200000) 0 == (0x7f7f8000, 0)
#guard r 0x5ea1d841 0 (put 32 0x7e800000) 0 == (0x007fc000, 0)
#guard r 0x5ea1d841 0 (put 32 0x7f000000) 0 == (0x003fe000, 0)
-- `frecpe d1, d2` of 1.0: exponent 2045 - 1023 = 1022, fraction 0xff << 44.
#guard r 0x5ee1d841 0 (put 64 0x3ff0000000000000) 0 == (0x3feff00000000000, 0)
-- `frsqrte s1, s2` (`FPRSqrtEstimate`): 1.0 (odd exponent 127: scaled 128 → a = 257, b = 1022,
-- estimate 511, exponent (380 - 127) / 2 = 126); 4.0 (exponent 125); 2.0 (even exponent 128:
-- scaled 256 → a = 514, b = 722, estimate 361 → 0x69, exponent 126); -1.0: default NaN,
-- InvalidOp; +Inf: +0; -0: -Inf, DivideByZero.
#guard r 0x7ea1d841 0 (put 32 0x3f800000) 0 == (0x3f7f8000, 0)
#guard r 0x7ea1d841 0 (put 32 0x40800000) 0 == (0x3eff8000, 0)
#guard r 0x7ea1d841 0 (put 32 0x40000000) 0 == (0x3f348000, 0)
#guard r 0x7ea1d841 0 (put 32 0xbf800000) 0 == (0x7fc00000, IOC)
#guard r 0x7ea1d841 0 (put 32 0x7f800000) 0 == (0, 0)
#guard r 0x7ea1d841 0 (put 32 0x80000000) 0 == (0xff800000, DZC)
-- `frecpx s1, s2`: 1.0 (exp 0x7f → NOT = 0x80): 2.0; 0 → exponent 0xfe; signalling NaN quietened.
#guard r 0x5ea1f841 0 (put 32 0x3f800000) 0 == (0x40000000, 0)
#guard r 0x5ea1f841 0 (put 32 0x00000000) 0 == (0x7f000000, 0)
#guard r 0x5ea1f841 0 (put 32 0x7f800001) 0 == (0x7fc00001, IOC)

-- Three same, floating point.
-- `fabd d1, d2, d3`: |1.0 - 3.0| = 2.0.
#guard r 0x7ee3d441 0 (put 64 0x3ff0000000000000) (put 64 0x4008000000000000) ==
  (0x4000000000000000, 0)
-- `fmulx s1, s2, s3`: Inf * -0 = -2.0; 2 * 3 = 6.
#guard r 0x5e23dc41 0 (put 32 0x7f800000) (put 32 0x80000000) == (0xc0000000, 0)
#guard r 0x5e23dc41 0 (put 32 0x40000000) (put 32 0x40400000) == (0x40c00000, 0)
-- `frecps s1, s2, s3`: 2 - 2.0 * 0.5 = 1.0; Inf * 0 gives 2.0; a quiet NaN first operand comes
-- back negated (`op1 = FPNeg(op1)` before NaN processing).
#guard r 0x5e23fc41 0 (put 32 0x40000000) (put 32 0x3f000000) == (0x3f800000, 0)
#guard r 0x5e23fc41 0 (put 32 0x7f800000) (put 32 0x00000000) == (0x40000000, 0)
#guard r 0x5e23fc41 0 (put 32 0x7fc00000) (put 32 0x3f800000) == (0xffc00000, 0)
-- `frsqrts s1, s2, s3`: (3 - 1) / 2 = 1.0; (3 - 3) / 2 = +0; a = -max, b = 2:
-- (3 + 2 * max) / 2 = max + 1.5 rounds to max (one rounding, no overflow), inexact.
#guard r 0x5ea3fc41 0 (put 32 0x3f800000) (put 32 0x3f800000) == (0x3f800000, 0)
#guard r 0x5ea3fc41 0 (put 32 0x40400000) (put 32 0x3f800000) == (0, 0)
#guard r 0x5ea3fc41 0 (put 32 0xff7fffff) (put 32 0x40000000) == (0x7f7fffff, IXC)
-- `facgt d1, d2, d3`: |-3| > |2|. `facge s1, s2, s3`: |-2| >= |2|.
#guard r 0x7ee3ec41 0 (put 64 0xc008000000000000) (put 64 0x4000000000000000) == (ones 64, 0)
#guard r 0x7e23ec41 0 (put 32 0xc0000000) (put 32 0x40000000) == (ones 32, 0)
-- `fcmgt s1, s2, s3` with a quiet NaN: false, InvalidOp. `fcmeq s1, s2, s3`: quiet NaN false
-- without a flag, signalling NaN with InvalidOp. `fcmge d1, d2, d3`: 1.0 >= 1.0.
#guard r 0x7ea3e441 0 (put 32 0x7fc00000) (put 32 0x3f800000) == (0, IOC)
#guard r 0x5e23e441 0 (put 32 0x7fc00000) (put 32 0x3f800000) == (0, 0)
#guard r 0x5e23e441 0 (put 32 0x7f800001) (put 32 0x3f800000) == (0, IOC)
#guard r 0x7e63e441 0 (put 64 0x3ff0000000000000) (put 64 0x3ff0000000000000) == (ones 64, 0)

-- Pairwise (`op(element0, element1)` of `Vn`).
-- `faddp d1, v2.2d`: 1.0 + 2.0. `faddp s1, v2.2s`: 1.0 + 2.0 (upper half of V2 ignored).
#guard r 0x7e70d841 0 0x40000000000000003ff0000000000000 0 == (0x4008000000000000, 0)
#guard r 0x7e30d841 0 0xa5a5a5a5a5a5a5a5400000003f800000 0 == (0x40400000, 0)
-- `fmaxp s1, v2.2s` of (qNaN, 1.0): the NaN; `fmaxnmp`: 1.0. `fminp d1, v2.2d` of (-0, +0): -0.
#guard r 0x7e30f841 0 0xa5a5a5a5a5a5a5a53f8000007fc00000 0 == (0x7fc00000, 0)
#guard r 0x7e30c841 0 0xa5a5a5a5a5a5a5a53f8000007fc00000 0 == (0x3f800000, 0)
#guard r 0x7ef0f841 0 0x00000000000000008000000000000000 0 == (0x8000000000000000, 0)

/-! ## Corpus words execute

Every corpus word runs to `pc + 4` on the background state (no `.Exception`). -/
#guard corpusWords.all fun w =>
  let t := run w s0
  t.status == .Running && t.pc == 0x400004

/-! ## Gating through v2's `Step`

On a CPU without `HWCAP_ASIMD` the instruction raises `SIGILL`; on the full CPU it executes. -/
def stepOn (cpu : Cpu) (w : BitVec 32) (s : State) : State :=
  match V2.decode simdScalar w with
  | some d => execDecoded cpu {} d s
  | none => s.setStatus (.Exception "test: does not decode")

#guard simdScalar.reqs (match SimdScalar.decode 0x5f785508 with | some i => i | none => .pairwise 0 0 0 0)
  == fpsimd
#guard (stepOn { hwcap := 1, hwcap2 := 0, midr := 0 } 0x5f785508 s0).status
  == .Exception "SIGILL: instruction not implemented by this CPU"
#guard (stepOn (Cpu.full 0) 0x5f785508 (s0.writeVReg128 8 (put 64 0x0123456789abcdef))).readVReg128 8
  == 0xef00000000000000

/-! ## No decoded word fails closed

Every one of the 1939 decoded class words runs to `pc + 4` (whether an instruction ends in
`.Exception` depends only on its fields, never on register values): the `.Exception` branches of
`Def_Arm64V2_SimdScalar` (`undefinedFields`, and the `.error` results of v1's vector evaluators) are
unreachable from the decoder. -/
#guard decoded.all fun w =>
  let t := run w s0
  t.status == .Running && t.pc == 0x400004
