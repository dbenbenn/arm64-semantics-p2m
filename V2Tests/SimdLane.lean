/-
Checks for `Arm64.V2.simdLane` (AdvSIMD load/store single structure).
Run from the repo root: `lake env lean V2Tests/SimdLane.lean` (after
`lake build Definitions.Def_Arm64V2_SimdLane`). Every `#guard` fails the file if it is false.
Instruction words were assembled with LLVM 21 `llvm-mc --triple=aarch64 -mattr=+all`.
-/
import Definitions.Def_Arm64V2_SimdLane
import Definitions.Def_Arm64V2_Semantics

open Arm64 Arm64.V2

/-- Decodes in v2 (with this extension), and only through the extension. -/
def viaExt (w : BitVec 32) : Bool :=
  match V2.decode simdLane w with
  | some (.ext _) => true
  | _ => false

/-! ## (a) Corpus words

The 16 words of `coverage/work/undecodable.hex` that `llvm-objdump` disassembles as a
single-structure `ld`/`st` (59 occurrences in libcrypto and libgcrypt). -/

def corpusWords : List (BitVec 32) :=
  [0x4dffb074, 0x0dbfa013, 0x0dffa004, 0x0dffb004, 0x0dbfa020, 0x0d20b020, 0x4dffa004, 0x0dbfb020,
   0x4d20a020, 0x0d60a004, 0x0dffb144, 0x4d60a144, 0x0dffa00c, 0x0dffb00c, 0x4dffa00c, 0x4dbfa020]

#guard corpusWords.length == 16
#guard corpusWords.all (fun w => (Arm64.decode w).isNone)
#guard corpusWords.all viaExt

/-! ## Whole-class decode checks

Every word of both classes with `Rn = x3`, `Rt = v5` and (post-index) `Rm ∈ {31, x2}`:
2 × 2 × 2 × 8 × 2 × 4 field values × 3 addressing forms = 1536 words. -/

def classWords : List (BitVec 32) := Id.run do
  let mut out : List (BitVec 32) := []
  for mode in [0, 1, 2] do
    for L in [0, 1] do
      for R in [0, 1] do
        for Q in [0, 1] do
          for op in List.range 8 do
            for sb in [0, 1] do
              for sz in List.range 4 do
                let base := (Q <<< 30) ||| (0b0011010 <<< 23) ||| (L <<< 22) ||| (R <<< 21) |||
                  (op <<< 13) ||| (sb <<< 12) ||| (sz <<< 10) ||| (3 <<< 5) ||| 5
                let w := if mode == 0 then base
                  else base ||| (1 <<< 23) ||| ((if mode == 1 then 31 else 2) <<< 16)
                out := out ++ [BitVec.ofNat 32 w]
  return out

/-- The fields of a class word (the decoder's field extraction, without its filters). -/
def fieldsOf (w : BitVec 32) : SimdLaneInstr :=
  { isLoad := w.getLsbD 22, q := w.getLsbD 30, rBit := w.getLsbD 21, postIdx := w.getLsbD 23,
    rm := w.extractLsb' 16 5, opcode := w.extractLsb' 13 3, sBit := w.getLsbD 12,
    size := w.extractLsb' 10 2, rn := Reg.fromSPBits (w.extractLsb' 5 5),
    vt := w.extractLsb' 0 5 }

def aslValid (w : BitVec 32) : Bool := (laneShape (fieldsOf w)).isSome

/-- The ST3 post-index words (store, `R = 0`, `opcode<0> = 1`, post-index), which v1 decodes as
`.st1SinglePost` and ends with "unsupported AdvSIMD". -/
def st3Post (w : BitVec 32) : Bool :=
  w.getLsbD 23 && !w.getLsbD 22 && !w.getLsbD 21 && w.getLsbD 13

#guard classWords.length == 1536
-- `laneShape` accepts exactly the words LLVM 21 `llvm-objdump --mattr=+all` disassembles
-- (816 of the 1536, checked by count, sum and sum of squares mod 2^61 - 1 of the word values).
#guard (classWords.filter aslValid).length == 816
#guard ((classWords.filter aslValid).map BitVec.toNat).foldl (· + ·) 0 == 623997633008
#guard ((classWords.filter aslValid).map (fun w => w.toNat * w.toNat)).foldl (· + ·) 0
    % (2 ^ 61 - 1) == 2190393415567738084
-- The extension never decodes an UNDEFINED word.
#guard classWords.all (fun w => !aslValid w → (decodeSimdLane w).isNone)
-- A valid word is decoded by exactly one of v1 and the extension, except ST3 post-index (both;
-- v1 wins in v2).
#guard classWords.all (fun w => !aslValid w || st3Post w ||
  ((Arm64.decode w).isSome != (decodeSimdLane w).isSome))
#guard classWords.all (fun w => !(aslValid w && st3Post w) ||
  ((Arm64.decode w).isSome && (decodeSimdLane w).isSome))
-- Every valid word decodes in v2.
#guard classWords.all (fun w => !aslValid w || (V2.decode simdLane w).isSome)
-- The extension decodes no word outside the two classes (spot check: v1 single-structure
-- neighbours of other classes, e.g. LD1 multiple structures, `ldr q0, [x0]`, `nop`).
#guard [0x4c407000#32, 0x3dc00000#32, 0xd503201f#32, 0x4cdf0800#32].all
  (fun w => (decodeSimdLane w).isNone)

/-! ## (b) Known-answer checks -/

/-- Byte at address `a` in the test memory: a value that depends on every address bit we use. -/
def byteAt (a : BitVec 64) : BitVec 8 := (a.truncate 8) ^^^ ((a >>> 8).truncate 8) ^^^ 0x5a#8

/-- `[0x1000, 0x1100)` read-write, `[0x2000, 0x2100)` read-only, `[0x3000, 0x300c)` read-write
(the next byte is unmapped), stack `[0x8000, 0x8100)` read-write; everything else unmapped. -/
def perm (a : BitVec 64) : Option Perm :=
  if 0x1000 ≤ a.toNat ∧ a.toNat < 0x1100 then some Perm.rw
  else if 0x2000 ≤ a.toNat ∧ a.toNat < 0x2100 then some Perm.ro
  else if 0x3000 ≤ a.toNat ∧ a.toNat < 0x300c then some Perm.rw
  else if 0x8000 ≤ a.toNat ∧ a.toNat < 0x8100 then some Perm.rw
  else none

/-- Distinct 128-bit pattern for V`r`. -/
def vpat (r : Nat) : BitVec 128 :=
  BitVec.ofNat 128 (0x0f0e0d0c0b0a09080706050403020100 + r * 0x10101010101010101010101010101010)

def s0 : State := Id.run do
  let mut s : State := { mem := Memory.ofFn byteAt perm, pc := 0x400000, sp := 0x8000 }
  for r in List.range 32 do
    s := s.writeVReg128 (BitVec.ofNat 5 r) (vpat r)
  return s

def run (w : BitVec 32) (s : State) : State :=
  match decodeSimdLane w with
  | some i => simdLane.exec i s
  | none => s.setStatus (.Exception "test: does not decode")

def lane (v : BitVec 128) (esize idx : Nat) : Nat := (getSimdLane v esize idx).toNat

/-- Only `V(vt+k)` for `k < n` differ between `s` and `t` (others unchanged). -/
def othersUnchanged (s t : State) (vt n : Nat) : Bool :=
  (List.range 32).all fun r =>
    ((r + 32 - vt) % 32 < n) || s.readVReg128 (BitVec.ofNat 5 r) == t.readVReg128 (BitVec.ofNat 5 r)

/-- All 128-bit lanes of `v` except lane `idx` equal those of `u`. -/
def otherLanesSame (u v : BitVec 128) (esize idx : Nat) : Bool :=
  (List.range (128 / esize)).all fun j => j == idx || lane u esize j == lane v esize j

-- 1. `ld4 { v4.s, v5.s, v6.s, v7.s }[1], [x0], #16` (corpus word): lane 1 of V4..V7 from four
--    consecutive words, other lanes kept, x0 += 16.
section
def t1 := run 0x0dffb004 (s0.writeReg64 (.gpr 0) 0x1000)
#guard t1.status == .Running
#guard t1.pc == 0x400004
#guard t1.readReg64 (.gpr 0) == 0x1010
#guard (List.range 4).all fun k =>
  lane (t1.readVReg128 (BitVec.ofNat 5 (4 + k))) 32 1 == (s0.mem.read32 (0x1000 + BitVec.ofNat 64 (4 * k))).toNat
#guard (List.range 4).all fun k =>
  otherLanesSame (s0.readVReg128 (BitVec.ofNat 5 (4 + k))) (t1.readVReg128 (BitVec.ofNat 5 (4 + k))) 32 1
#guard othersUnchanged s0 t1 4 4
#guard t1.mem.read64 0x1000 == s0.mem.read64 0x1000
#eval (t1.readVReg128 4, t1.readVReg128 7, s0.mem.read32 0x1000, s0.mem.read32 0x100c)
end

-- 2. `ld4 { v30.s, v31.s, v0.s, v1.s }[0], [x0]`: registers wrap modulo 32; no writeback.
section
def t2 := run 0x0d60a01e (s0.writeReg64 (.gpr 0) 0x1040)
#guard t2.status == .Running
#guard t2.readReg64 (.gpr 0) == 0x1040
#guard [30, 31, 0, 1].zip (List.range 4) |>.all fun (r, k) =>
  lane (t2.readVReg128 (BitVec.ofNat 5 r)) 32 0 == (s0.mem.read32 (0x1040 + BitVec.ofNat 64 (4 * k))).toNat
    && otherLanesSame (s0.readVReg128 (BitVec.ofNat 5 r)) (t2.readVReg128 (BitVec.ofNat 5 r)) 32 0
#guard othersUnchanged s0 t2 30 4
end

-- 3. `st4 { v0.s, v1.s, v2.s, v3.s }[2], [x1]` (corpus word): sixteen bytes, lane 2 of V0..V3.
section
def t3 := run 0x4d20a020 (s0.writeReg64 (.gpr 1) 0x1080)
#guard t3.status == .Running
#guard t3.readReg64 (.gpr 1) == 0x1080
#guard (List.range 4).all fun k =>
  (t3.mem.read32 (0x1080 + BitVec.ofNat 64 (4 * k))).toNat == lane (vpat k) 32 2
#guard t3.mem.read8 0x107f == s0.mem.read8 0x107f && t3.mem.read8 0x1090 == s0.mem.read8 0x1090
#guard othersUnchanged s0 t3 0 0
#eval (t3.mem.read64 0x1080, t3.mem.read64 0x1088)
end

-- 4. Register post-index: `ld2 { v0.b, v1.b }[15], [x0], x2`; x0 += x2.
section
def t4 := run 0x4de21c00 ((s0.writeReg64 (.gpr 0) 0x10f0).writeReg64 (.gpr 2) 0xfffffffffffffff0)
#guard t4.status == .Running
#guard t4.readReg64 (.gpr 0) == 0x10e0
#guard lane (t4.readVReg128 0) 8 15 == (s0.mem.read8 0x10f0).toNat
#guard lane (t4.readVReg128 1) 8 15 == (s0.mem.read8 0x10f1).toNat
#guard otherLanesSame (vpat 0) (t4.readVReg128 0) 8 15 && otherLanesSame (vpat 1) (t4.readVReg128 1) 8 15
#guard othersUnchanged s0 t4 0 2
end

-- 5. `st3 { v0.b, v1.b, v2.b }[3], [x1], #3` and `st3 { v5.h, v6.h, v7.h }[5], [x3], #6`:
--    ST3 post-index. v1 decodes these words itself (and faults); run the extension directly.
section
#guard (Arm64.decode 0x0d9f2c20).isSome && (Arm64.decode 0x4d9f6865).isSome
def t5 := run 0x0d9f2c20 (s0.writeReg64 (.gpr 1) 0x1001)
#guard t5.status == .Running && t5.readReg64 (.gpr 1) == 0x1004
#guard (List.range 3).all fun k => (t5.mem.read8 (0x1001 + BitVec.ofNat 64 k)).toNat == lane (vpat k) 8 3
def t5b := run 0x4d9f6865 (s0.writeReg64 (.gpr 3) 0x1011)
#guard t5b.status == .Running && t5b.readReg64 (.gpr 3) == 0x1017
#guard (List.range 3).all fun k =>
  (t5b.mem.read16 (0x1011 + BitVec.ofNat 64 (2 * k))).toNat == lane (vpat (5 + k)) 16 5
end

-- 6. `ld3 { v5.d, v6.d, v7.d }[1], [x3]`: doublewords into lane 1 (unaligned address).
section
def t6 := run 0x4d40a465 (s0.writeReg64 (.gpr 3) 0x1003)
#guard t6.status == .Running
#guard (List.range 3).all fun k =>
  lane (t6.readVReg128 (BitVec.ofNat 5 (5 + k))) 64 1 == (s0.mem.read64 (0x1003 + BitVec.ofNat 64 (8 * k))).toNat
    && lane (t6.readVReg128 (BitVec.ofNat 5 (5 + k))) 64 0 == lane (vpat (5 + k)) 64 0
end

-- 7. Replicate: `ld2r { v0.8h, v1.8h }, [x0]` (Q = 1) and `ld3r { v2.2s, v3.2s, v4.2s }, [x0], #12`
--    (Q = 0: upper 64 bits zeroed).
section
def t7 := run 0x4d60c400 (s0.writeReg64 (.gpr 0) 0x1020)
#guard t7.status == .Running && t7.readReg64 (.gpr 0) == 0x1020
#guard (List.range 2).all fun k => (List.range 8).all fun j =>
  lane (t7.readVReg128 (BitVec.ofNat 5 k)) 16 j == (s0.mem.read16 (0x1020 + BitVec.ofNat 64 (2 * k))).toNat
def t7b := run 0x0ddfe802 (s0.writeReg64 (.gpr 0) 0x1020)
#guard t7b.status == .Running && t7b.readReg64 (.gpr 0) == 0x102c
#guard (List.range 3).all fun k =>
  let v := t7b.readVReg128 (BitVec.ofNat 5 (2 + k))
  let e := (s0.mem.read32 (0x1020 + BitVec.ofNat 64 (4 * k))).toNat
  lane v 32 0 == e && lane v 32 1 == e && lane v 64 1 == 0
#guard othersUnchanged s0 t7b 2 3
#eval (t7b.readVReg128 2, t7b.readVReg128 4)
end

-- 8. SP base: `ld4r { v8.1d, v9.1d, v10.1d, v11.1d }, [sp], x5` (SP += x5) and
--    `st2 { v1.d, v2.d }[1], [sp]`; then a misaligned SP faults with no state change.
section
def t8 := run 0x0de5efe8 (s0.writeReg64 (.gpr 5) 0x20)
#guard t8.status == .Running && t8.sp == 0x8020
#guard (List.range 4).all fun k =>
  t8.readVReg128 (BitVec.ofNat 5 (8 + k)) == (s0.mem.read64 (0x8000 + BitVec.ofNat 64 (8 * k))).zeroExtend 128
def t8b := run 0x4d2087e1 s0
#guard t8b.status == .Running && t8b.sp == 0x8000
#guard (t8b.mem.read64 0x8000).toNat == lane (vpat 1) 64 1 && (t8b.mem.read64 0x8008).toNat == lane (vpat 2) 64 1
def t8c := run 0x4d2087e1 { s0 with sp := 0x8008 }
#guard t8c.status == .Exception "SP alignment fault"
#guard t8c.pc == s0.pc && t8c.mem.read64 0x8008 == s0.mem.read64 0x8008
end

-- 9. Permission faults. The check covers the whole transfer: a load whose last element is unmapped,
--    a store to read-only memory, and a store whose last byte is unmapped all fault before any
--    register, memory or base update.
section
-- ld4 {v4.s-v7.s}[1], [x0], #16 at 0x3000: bytes 0x3000..0x300b mapped, 0x300c..0x300f not.
def t9 := run 0x0dffb004 (s0.writeReg64 (.gpr 0) 0x3000)
#guard t9.status == .Exception "permission fault"
#guard t9.readReg64 (.gpr 0) == 0x3000 && t9.pc == s0.pc
#guard othersUnchanged s0 t9 0 0
-- Same load from read-only memory succeeds.
#guard (run 0x0dffb004 (s0.writeReg64 (.gpr 0) 0x2000)).status == .Running
-- st4 {v0.s-v3.s}[2], [x1] to read-only memory.
def t9b := run 0x4d20a020 (s0.writeReg64 (.gpr 1) 0x2000)
#guard t9b.status == .Exception "permission fault"
#guard (List.range 16).all fun k => t9b.mem.read8 (0x2000 + BitVec.ofNat 64 k) == s0.mem.read8 (0x2000 + BitVec.ofNat 64 k)
-- st4 {v0.s-v3.s}[2], [x1] at 0x3000: the first twelve bytes are writable but are not written.
def t9c := run 0x4d20a020 (s0.writeReg64 (.gpr 1) 0x3000)
#guard t9c.status == .Exception "permission fault"
#guard (List.range 12).all fun k => t9c.mem.read8 (0x3000 + BitVec.ofNat 64 k) == s0.mem.read8 (0x3000 + BitVec.ofNat 64 k)
-- Replicating load from unmapped memory.
#guard (run 0x4d60c400 (s0.writeReg64 (.gpr 0) 0x5000)).status == .Exception "permission fault"
end

-- 10. Feature gating through v2's `execDecoded`: without `HWCAP_ASIMD` the corpus word raises SIGILL.
section
def noSimd : Cpu := { hwcap := 0, hwcap2 := 0, midr := 0 }
#guard (match V2.decode simdLane 0x0dffb004 with
  | some d => (execDecoded noSimd {} d (s0.writeReg64 (.gpr 0) 0x1000)).status == (sigill s0).status
  | none => false)
end
