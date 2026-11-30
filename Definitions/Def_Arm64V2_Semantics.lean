/-
New for prove2.me (semantics v2); not part of upstream google-deepmind/code-verification.
Licensed under the Apache License, Version 2.0, like the rest of this repository.
-/

module

public import Definitions.Def_Arm64V2_Ext
public import Definitions.Def_Arm64V2_BaseReqs

/-!
# `Arm64.V2.Step`: small-step semantics with an extension and a CPU

`Arm64.V2.Step E cpu prog` is v1's `Arm64.Step prog` with three changes:

1. **Decoding.** A word v1's `Arm64.decode` rejects is offered to the extension `E`
   (`Arm64.V2.decode`).
2. **Feature gating.** An instruction whose capability bits (`baseReqs`, `E.reqs`) `cpu` does
   not report raises `SIGILL` (`Arm64.V2.sigill`) instead of executing.
3. **`MIDR_EL1`.** An EL0 `MRS Xt, MIDR_EL1` (system register `0x4000`) returns `cpu.midr`
   when `cpu` reports `HWCAP_CPUID`, as Linux emulates it, and raises `SIGILL` otherwise. In v1
   it ends the run with "unmodeled system register".

Everything else (`Program`, hooks, memory, `KeepsFrozen`, the halting rules) is v1's, unchanged.
With `E = Ext.empty` and a CPU reporting every bit, a run v1 completes is also a v2 run.
-/

@[expose] public section

namespace Arm64.V2

/-- A decoded v2 instruction: v1's, or the extension's. -/
inductive Decoded (E : Ext) where
  | base (i : Arm64.Instr)
  | ext (i : E.Instr)

/-- v2 decoding: v1's decoder first, then the extension's. -/
def decode (E : Ext) (w : BitVec 32) : Option (Decoded E) :=
  match Arm64.decode w with
  | some i => some (.base i)
  | none => (E.decode w).map .ext

/-- Capability bits a decoded instruction needs. -/
def Decoded.reqs {E : Ext} : Decoded E → List HwcapBit
  | .base i => baseReqs i
  | .ext i => E.reqs i

/-- The system-register field of `MIDR_EL1` (op0 = 3, op1 = 0, CRn = 0, CRm = 0, op2 = 0). -/
def midrSysReg : BitVec 15 := 0x4000#15

/-- Execute a v1 instruction on `cpu`: the emulated `MIDR_EL1` read, otherwise v1's semantics. -/
def execBase (cpu : Cpu) (prog : Program) (i : Arm64.Instr) (s : State) : State :=
  match i with
  | .sysReg true sysreg rt =>
    if sysreg = midrSysReg then
      if cpu.has Hwcap.CPUID then (s.writeReg64 rt cpu.midr).advancePC else sigill s
    else prog.evalInst i s
  | _ => prog.evalInst i s

/-- Execute a decoded instruction on `cpu`, raising `SIGILL` when `cpu` lacks a capability. -/
def execDecoded {E : Ext} (cpu : Cpu) (prog : Program) (d : Decoded E) (s : State) : State :=
  if cpu.hasAll d.reqs then
    match d with
    | .base i => execBase cpu prog i s
    | .ext i => E.exec i s
  else sigill s

/-- v2 fetch from memory: as `Program.fetchMem`, with v2 decoding. -/
def fetchMem (E : Ext) (prog : Program) (m : Memory) (pc : BitVec 64) : Option (Decoded E) :=
  if (prog.externAt? pc).isSome then none
  else if pc.toNat % 4 ≠ 0 then none
  else if !m.canExec pc 4 then none
  else decode E (m.read32 pc)

/-- v2 small-step relation. Same four rules as `Arm64.Step`, with v2 fetch and execution. -/
inductive Step (E : Ext) (cpu : Cpu) (prog : Program) : State → State → Prop where
  /-- Execute one fetched and decoded instruction (or raise `SIGILL`, see `execDecoded`). -/
  | exec {s : State} {d : Decoded E}
      (h_run : s.status = .Running)
      (h_fetch : fetchMem E prog s.mem s.pc = some d) :
      Step E cpu prog s (execDecoded cpu prog d s)
  /-- Halt when nothing can be fetched at `s.pc` and it is not a hooked entry point. -/
  | halt_unmapped {s : State}
      (h_run : s.status = .Running)
      (h_fetch : fetchMem E prog s.mem s.pc = none)
      (h_ext : prog.externAt? s.pc = none) :
      Step E cpu prog s { s with status := .Halted }
  /-- A hooked call, exactly as `Arm64.Step.externHook`. -/
  | externHook {s : State} {f : State → State}
      (h_run : s.status = .Running)
      (h_ext : prog.externAt? s.pc = some f)
      (h_keep : s.mem.KeepsFrozen (f s).mem)
      (h_symtab : (f s).symtab = s.symtab := by rfl) :
      Step E cpu prog s (f s)
  /-- A hook that would change frozen memory or the symbol table faults, as in v1. -/
  | extern_fault {s : State} {f : State → State}
      (h_run : s.status = .Running)
      (h_ext : prog.externAt? s.pc = some f)
      (h_nkeep : ¬ (s.mem.KeepsFrozen (f s).mem ∧ (f s).symtab = s.symtab)) :
      Step E cpu prog s { s with status := .Exception "extern hook modified read-only memory or symbol table" }

/-- Reflexive-transitive closure of `Step`. -/
inductive Steps (E : Ext) (cpu : Cpu) (prog : Program) : State → State → Prop where
  | refl (s : State) : Steps E cpu prog s s
  | step {s1 s2 s3 : State} (h1 : Step E cpu prog s1 s2) (h2 : Steps E cpu prog s2 s3) :
      Steps E cpu prog s1 s3

/-- Execution that stops as soon as `stop` holds, as `Arm64.StepsUntil`. -/
inductive StepsUntil (E : Ext) (cpu : Cpu) (prog : Program) (stop : State → Prop) :
    State → State → Prop where
  | refl (s : State) : StepsUntil E cpu prog stop s s
  | step {s1 s2 s3 : State}
      (h_cont : ¬ stop s1)
      (h_step : Step E cpu prog s1 s2)
      (h_rest : StepsUntil E cpu prog stop s2 s3) :
      StepsUntil E cpu prog stop s1 s3

end Arm64.V2
