/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

/-
MODIFIED for prove2.me (republication of DeepMind's asm-verify v0.101.0, upstream
google-deepmind/code-verification commit f7d4b32a, file `asm-verify/Arm64/Trusted/Syscalls/Mm/Mprotect.lean`):
every import renamed to its bundle `Definitions.Def_Arm64v101_…`.
No other change.
-/

module

public import Definitions.Def_Arm64v101_AsmCore_Syscalls_Mm_Mprotect
public import Definitions.Def_Arm64v101_Syscalls_Include_Uapi
public import Definitions.Def_Arm64v101_Syscalls_Mm_Mmap

/-!
# Linux `mprotect` Syscall (`Arm64.Trusted.Syscalls.Mm.Mprotect`)

Linux AArch64 syscall number (`SYS_MPROTECT = 226`), re-export of `MMAP_PROT_RX`, and
`State`-level adapter delegating to `AsmCore.Syscalls.Mm.Mprotect`.
-/

@[expose] public section

namespace Arm64

export AsmCore (MMAP_PROT_RX)

/-- Linux AArch64 `__NR_mprotect` (`226`, `include/uapi/asm-generic/unistd.h`). -/
def SYS_MPROTECT : BitVec 64 := 226#64

/-- Compute the AArch64 I-cache dirty range for `Arm64.execMprotect`: returns
    `some (addr, span)` iff `AsmCore.execMprotect` performed a non-empty one-way W^X freeze
    (`Perm.rw → Perm.rx`) over `[addr, addr + span)` (either full-range `span = size` returning
    `0`, or partial-range prefix `span = pref` returning `-ENOMEM` before an unmapped hole). -/
def execMprotectDirtySpan (s : State) (sr : AsmCore.SyscallResult) : Option (BitVec 64 × Nat) :=
  let args := arm64Args s
  let addr := arm64Abi.untagAddr args.a0
  let len := args.a1.toNat
  let size := AsmCore.pageAlignUp len
  if sr.writeRet && args.a2 == MMAP_PROT_RX && len != 0 &&
      addr.toNat % AsmCore.PAGE_SIZE == 0 &&
      decide (len ≤ 2 ^ 64 - AsmCore.PAGE_SIZE) &&
      decide (addr.toNat + size < 2 ^ 64) &&
      decide (addr.toNat + size ≤ arm64Abi.userVaLimit.toNat) then
    if sr.ret == 0#64 && s.mem.allPerm (· == some Perm.rw) addr size then
      some (addr, size)
    else if sr.ret == -AsmCore.ENOMEM then
      let pref := AsmCore.mappedPagePrefix s.mem addr size
      if pref != 0 && s.mem.allPerm (· == some Perm.rw) addr pref then
        some (addr, pref)
      else
        none
    else
      none
  else
    none

/-- `mprotect(addr, len, prot)` (`SYS_MPROTECT = 226`). On a one-way W^X freeze
    (`Perm.rw → Perm.rx`, `len > 0` — either full-range returning `0` or partial-range mapped
    prefix returning `-ENOMEM`), marks the frozen span as `.dirty` in `s.icache` so subsequent
    AArch64 instruction fetches fail closed until architectural cache maintenance
    (`DC CVAU` → `DSB ISH` → `IC IVAU` → `DSB ISH` → `ISB`) completes. -/
def execMprotect (s : State) : State :=
  let args := arm64Args s
  let sr := AsmCore.execMprotect arm64Abi args s.mem s.os
  let s' := applySyscallResult s sr
  match execMprotectDirtySpan s sr with
  | some (addr, span) => s'.dirtyIcacheRange addr span
  | none => s'

end Arm64
