/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

/-
MODIFIED for prove2.me (republication of DeepMind's asm-verify v0.101.0, upstream
google-deepmind/code-verification commit f7d4b32a, file `asm-verify/Arm64/Trusted/Process/Effects.lean`):
every import renamed to its bundle `Definitions.Def_Arm64v101_…`.
No other change.
-/

module

public import Definitions.Def_Arm64v101_Process_Semantics

/-!
# Relational Whole-Binary Effect-Trace Specification (`Arm64.Trusted.Process.Effects`)

- **Layer / Role**: `Arm64` Trusted Computing Base (`Role::Spec`, `CoreInitOnly`, definitions only,
  0 theorems). Imports **only** `Arm64.Trusted.Process.Semantics`.
- **Purpose**: Minimal relational whole-binary specification over `ProcessRunsTo` and
  `ProcessExitsWithTrace` (single-run trace bounds use `ElfRunsTo ... (tracePost := ...)` directly,
  and constant-time specifications live in `Specs.Dsl.Ct`):
  - `ElfSyscallEquiv` (`syscallTrace trA = syscallTrace trB` + equal process outcomes).
-/

set_option autoImplicit false

@[expose] public section

namespace Arm64.Process

open Arm64

/-- Whole-binary equivalence including external syscall behavior: on every input in `pre`, both
    binaries terminate safely with identical logical `syscallTrace`s and identical observable
    process outcomes. Memory-mapping syscalls (`mmap`/`mremap`) emit `.svcObs` rather than
    `.syscall`, so their chosen addresses are omitted from `syscallTrace`, though nondeterministic
    syscall outcomes (such as spurious `mremap` `-ENOMEM`/`-EFAULT`) can still break equivalence
    if observable outcomes or subsequent I/O depend on them. -/
def ElfSyscallEquiv
    (elfA elfB : List (BitVec 8))
    (pre : ProcessInputs → Prop)
    (prog : Program := Program.pureMem)
    (cpuPre : CpuProfile → Prop := CpuProfile.Valid) : Prop :=
  ∃ imgA imgB,
    ElfImage.parse elfA = .ok imgA ∧
    ElfImage.parse elfB = .ok imgB ∧
    ∀ cpu, cpuPre cpu →
      ∀ inputs, pre inputs →
        cpu.AuxvConsistent inputs.init.auxv →
          ∃ s0A s0B,
            imgA.loadState inputs cpu = .ok s0A ∧
            imgB.loadState inputs cpu = .ok s0B ∧
            ProcessRunsTo prog (MtState.ofSingle s0A) (fun _ => True) ∧
            ProcessRunsTo prog (MtState.ofSingle s0B) (fun _ => True) ∧
            ∀ outA trA outB trB,
              ProcessExitsWithTrace prog (MtState.ofSingle s0A) outA trA →
              ProcessExitsWithTrace prog (MtState.ofSingle s0B) outB trB →
              syscallTrace trA = syscallTrace trB ∧
              outA.exitCode = outB.exitCode ∧
              outA.signal = outB.signal ∧
              outA.stdout = outB.stdout ∧
              outA.stderr = outB.stderr ∧
              outA.fs.entries = outB.fs.entries

/-- Pure-operational entry-point AAPCS64 function-call safety & functional correctness
    (`AbiCallOk` in TCB, zero Iris): from any valid initial single-threaded `MtState` at `entry`
    with unmapped sentinel return address `retAddr = x30` satisfying `pre`, every execution branch
    under `MtStepReachesTrace prog` reaches `retAddr` with callee-saved registers (`x19`–`x29`,
    `sp`) preserved and `post` holding of the final state and emitted trace. -/
def EntryCallOk (prog : Program) (entry : BitVec 64)
    (pre : MtState → Prop)
    (post : MtState → MtState → List Effect → Prop) : Prop :=
  ∀ ms0 ts0,
    ms0.threads mainTid = some ts0 →
    ms0.shared.groupExit = none →
    ts0.status = .Running →
    ts0.pc = entry →
    prog.fetchMem ms0.shared.mem (ts0.regs.read 30#5) = none →
    pre ms0 →
    MtStepReachesTrace prog (fun msf tr =>
      ∃ tsf,
        msf.threads mainTid = some tsf ∧
        msf.shared.groupExit = none ∧
        tsf.status = .Running ∧
        tsf.pc = ts0.regs.read 30#5 ∧
        tsf.sp = ts0.sp ∧
        (∀ i : BitVec 5, 19 ≤ i.toNat → i.toNat ≤ 29 → tsf.regs.read i = ts0.regs.read i) ∧
        post ms0 msf tr) ms0 []

/-- Pure-operational entry-point constant-time noninterference + functional correctness
    (`AbiCallCt` in TCB, zero Iris): the assembly entry point at `entry` implements pure
    specification `spec` on every valid `(pub0, sec)` input (inheriting `EntryCallOk`'s
    unmapped sentinel return-address `x30` and running-`mainTid` premises via `initState`) and
    emits constant-time-equivalent effect traces (`ctTraceEquiv tr₁ tr₂`) for any two secrets
    sharing the same public view `pub0`. -/
def EntryCallCt {Pub Sec : Type} (prog : Program) (entry : BitVec 64)
    (initState : Pub → Sec → MtState → Prop)
    (spec : Pub → Sec → MtState → MtState → Prop) : Prop :=
  (∀ p s, EntryCallOk prog entry (initState p s) (fun ms0 msf _ => spec p s ms0 msf)) ∧
  (∀ p s₁ s₂ ms0₁ ms0₂ msf₁ msf₂ tr₁ tr₂,
    initState p s₁ ms0₁ → initState p s₂ ms0₂ →
    (∃ ts0₁, ms0₁.threads mainTid = some ts0₁ ∧ ms0₁.shared.groupExit = none ∧
      ts0₁.status = .Running ∧ ts0₁.pc = entry ∧
      prog.fetchMem ms0₁.shared.mem (ts0₁.regs.read 30#5) = none) →
    (∃ ts0₂, ms0₂.threads mainTid = some ts0₂ ∧ ms0₂.shared.groupExit = none ∧
      ts0₂.status = .Running ∧ ts0₂.pc = entry ∧
      prog.fetchMem ms0₂.shared.mem (ts0₂.regs.read 30#5) = none) →
    MtStepsTrace prog ms0₁ msf₁ tr₁ →
    MtStepsTrace prog ms0₂ msf₂ tr₂ →
    (∃ ts0₁ tsf₁, ms0₁.threads mainTid = some ts0₁ ∧ msf₁.threads mainTid = some tsf₁ ∧
      msf₁.shared.groupExit = none ∧ tsf₁.status = .Running ∧
      tsf₁.pc = ts0₁.regs.read 30#5) →
    (∃ ts0₂ tsf₂, ms0₂.threads mainTid = some ts0₂ ∧ msf₂.threads mainTid = some tsf₂ ∧
      msf₂.shared.groupExit = none ∧ tsf₂.status = .Running ∧
      tsf₂.pc = ts0₂.regs.read 30#5) →
    ctTraceEquiv tr₁ tr₂)

end Arm64.Process

end
