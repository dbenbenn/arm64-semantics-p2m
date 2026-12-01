/-
Differential-testing driver for semantics v2 (not trusted, not a definition bundle).

Reads test cases from stdin, one per line, runs one v2 step on each
(`Arm64.V2.decode E` then `Arm64.V2.execDecoded (Cpu.full 0) {} d s`) and prints the resulting
state, one line per case. Format: see `v2-work/difftest/README.md`.

Usage: `diffstep <ext> [--hwcap H H2 [MIDR] | --midr MIDR | --decode]` with `<ext>` one of the
names in `exts` below. An optional input field after the memory window is the initial `TPIDR_EL0`;
the output line ends with the final `TPIDR_EL0`.
-/
import Definitions.Def_Arm64V2_Semantics
-- Group extensions: add `import Definitions.Def_Arm64V2_<Group>` here and a row to `exts`.
import Definitions.Def_Arm64V2_SimdScalar
import Definitions.Def_Arm64V2_SimdElem
import Definitions.Def_Arm64V2_SimdLane
import Definitions.Def_Arm64V2_CryptoSm
import Definitions.Def_Arm64V2_Isa

namespace Arm64.V2.DiffTest

open Arm64

/-- The selectable extensions. Adding a group is one row here (plus its import above). -/
def exts : List (String × Ext) :=
  [ ("empty", Ext.empty)
  , ("simdScalar", simdScalar)
  , ("simdElem", simdElem)
  , ("simdLane", simdLane)
  , ("cryptoSm", cryptoSm)
  , ("isa", isa) ]

def hexVal (c : Char) : Nat :=
  if '0' ≤ c ∧ c ≤ '9' then c.toNat - '0'.toNat
  else if 'a' ≤ c ∧ c ≤ 'f' then c.toNat - 'a'.toNat + 10
  else if 'A' ≤ c ∧ c ≤ 'F' then c.toNat - 'A'.toNat + 10
  else 0

def parseHex (s : String) : Nat :=
  s.foldl (fun acc c => acc * 16 + hexVal c) 0

def hexDigit (n : Nat) : Char :=
  if n < 10 then Char.ofNat ('0'.toNat + n) else Char.ofNat ('a'.toNat + n - 10)

/-- `n` as exactly `w` hex digits. -/
def toHexW (w : Nat) (n : Nat) : String := Id.run do
  let mut out : List Char := []
  let mut x := n
  for _ in [0:w] do
    out := hexDigit (x % 16) :: out
    x := x / 16
  return String.ofList out

def bvHex {n : Nat} (b : BitVec n) : String := toHexW ((n + 3) / 4) b.toNat

/-- Bytes of a hex string. -/
def parseBytes (s : String) : ByteArray := Id.run do
  let cs := s.toList.toArray
  let mut out := ByteArray.empty
  let mut i := 0
  while i + 1 < cs.size do
    out := out.push (UInt8.ofNat (hexVal cs[i]! * 16 + hexVal cs[i+1]!))
    i := i + 2
  return out

def pageSize : Nat := 4096

def permOf (c : Char) : Option Perm :=
  match c with
  | 'w' => some Perm.rw
  | 'r' => some Perm.ro
  | 'n' => some Perm.protNone
  | _ => none

/-- The test memory: pages at `base` with permission letters `perms` (one per page: `w` rw,
`r` ro, `n` PROT_NONE, `u` unmapped), zero except `bytes` at offset `woff`. -/
def mkMem (base : Nat) (perms : List Char) (woff : Nat) (bytes : ByteArray) : Memory :=
  let npages := perms.length
  let parr := perms.toArray
  ⟨fun a =>
    let an := a.toNat
    if base ≤ an ∧ an < base + npages * pageSize then
      let off := an - base
      match permOf parr[off / pageSize]! with
      | none => none
      | some p =>
        let b : UInt8 := if woff ≤ off ∧ off < woff + bytes.size then bytes[off - woff]! else 0
        some (some p, BitVec.ofNat 8 b.toNat)
    else none⟩

def statusStr : ExecStatus → String
  | .Running => "ok"
  | .Halted => "halted"
  | .Exited c => "exited:" ++ bvHex c
  | .Signaled s => "signaled:" ++ bvHex s
  | .Panicked => "panicked"
  | .OutOfMemory => "oom"
  | .Exception m => "exc:" ++ String.map (fun c => if c = ' ' then '_' else c) m

def nzcvOf (p : PState) : Nat :=
  (if p.n then 8 else 0) + (if p.z then 4 else 0) + (if p.c then 2 else 0) + (if p.v then 1 else 0)

def runCase (E : Ext) (cpu : Cpu) (fields : Array String) : String := Id.run do
  -- id word pc x0..x30 sp nzcv fpsr v0..v31 membase perms woff whex
  let f (i : Nat) : String := fields[i]!
  let id := f 0
  let word : BitVec 32 := BitVec.ofNat 32 (parseHex (f 1))
  let pc : BitVec 64 := BitVec.ofNat 64 (parseHex (f 2))
  let xs : Array (BitVec 64) := (Array.range 31).map fun i => BitVec.ofNat 64 (parseHex (f (3 + i)))
  let sp : BitVec 64 := BitVec.ofNat 64 (parseHex (f 34))
  let nzcv : BitVec 4 := BitVec.ofNat 4 (parseHex (f 35))
  let fpsr : BitVec 32 := BitVec.ofNat 32 (parseHex (f 36))
  let vs : Array (BitVec 128) := (Array.range 32).map fun i => BitVec.ofNat 128 (parseHex (f (37 + i)))
  let membase := parseHex (f 69)
  let perms := (f 70).toList
  let woff := parseHex (f 71)
  let wbytes := parseBytes (f 72)
  let tpidr : BitVec 64 := if fields.size > 73 then BitVec.ofNat 64 (parseHex (f 73)) else 0#64
  let mem := mkMem membase perms woff wbytes
  let s0 : State :=
    { regs := ⟨fun i => if i.toNat < 31 then xs[i.toNat]! else 0#64⟩
      vregs := ⟨fun i => vs[i.toNat]!⟩
      sp, pc, pstate := PState.ofBits4 nzcv, mem, fpsr, tpidrEl0 := tpidr }
  let s1 : State :=
    match decode E word with
    | none => { s0 with status := .Exception "undecodable" }
    | some d => execDecoded cpu {} d s0
  let mut out := id ++ " " ++ statusStr s1.status ++ " " ++ bvHex s1.pc
  for i in [0:31] do
    out := out ++ " " ++ bvHex (s1.regs.read (BitVec.ofNat 5 i))
  out := out ++ " " ++ bvHex s1.sp ++ " " ++ toHexW 1 (nzcvOf s1.pstate) ++ " " ++ bvHex s1.fpsr
  for i in [0:32] do
    out := out ++ " " ++ bvHex (s1.vregs.read (BitVec.ofNat 5 i))
  -- Memory bytes that changed (offsets from membase), scanned over every page (the emulators
  -- scan the whole pages too; base-ISA stores reach up to 32 KiB past their base register).
  let mut diffs : List String := []
  let lo := 0
  let hi := perms.length * pageSize
  for off in [lo:hi] do
    let a : BitVec 64 := BitVec.ofNat 64 (membase + off)
    let b1 := s1.mem.read8 a
    let b0 := s0.mem.read8 a
    if b1 != b0 then
      diffs := (toHexW 4 off ++ ":" ++ bvHex b1) :: diffs
  out := out ++ " " ++ (if diffs.isEmpty then "-" else String.intercalate "," diffs.reverse)
  out := out ++ " " ++ bvHex s1.tpidrEl0
  return out

end Arm64.V2.DiffTest

open Arm64.V2.DiffTest in
def main (args : List String) : IO UInt32 := do
  let name := args.headD "empty"
  match exts.find? (·.1 == name) with
  | none =>
    IO.eprintln ("unknown extension " ++ name ++ "; known: " ++ toString (exts.map (·.1)))
    return 2
  | some (_, E) =>
    let stdin ← IO.getStdin
    let stdout ← IO.getStdout
    -- `diffstep <ext> --hwcap <hwcap> <hwcap2>`: run on that CPU instead of `Cpu.full 0`.
    let cpu : Arm64.V2.Cpu := match args.drop 1 with
      | ["--hwcap", h, h2] => { hwcap := BitVec.ofNat 64 (parseHex h), hwcap2 := BitVec.ofNat 64 (parseHex h2), midr := 0#64 }
      | ["--hwcap", h, h2, m] => { hwcap := BitVec.ofNat 64 (parseHex h), hwcap2 := BitVec.ofNat 64 (parseHex h2), midr := BitVec.ofNat 64 (parseHex m) }
      | ["--midr", m] => Arm64.V2.Cpu.full (BitVec.ofNat 64 (parseHex m))
      | _ => Arm64.V2.Cpu.full 0
    -- `diffstep <ext> --decode`: one hex word per line in, `1` if v1 rejects it and the
    -- extension accepts it, `b` if v1 accepts it, `0` otherwise.
    if args.drop 1 == ["--decode"] then
      repeat
        let line ← stdin.getLine
        if line.isEmpty then break
        let w : BitVec 32 := BitVec.ofNat 32 (parseHex line.trimAscii.toString)
        let r := match Arm64.decode w with
          | some _ => "b"
          | none => if (E.decode w).isSome then "1" else "0"
        stdout.putStrLn r
      return 0
    repeat
      let line ← stdin.getLine
      if line.isEmpty then break
      let line := line.trimAsciiEnd.toString
      if line.isEmpty then continue
      let fields := (line.splitOn " ").toArray
      if fields.size < 73 then
        stdout.putStrLn (fields[0]! ++ " badinput")
      else
        stdout.putStrLn (runCase E cpu fields)
      stdout.flush
    return 0
