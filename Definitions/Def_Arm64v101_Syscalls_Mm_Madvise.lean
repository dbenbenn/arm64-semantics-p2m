/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

/-
MODIFIED for prove2.me (republication of DeepMind's asm-verify v0.101.0, upstream
google-deepmind/code-verification commit f7d4b32a, file `asm-verify/Arm64/Trusted/Syscalls/Mm/Madvise.lean`):
every import renamed to its bundle `Definitions.Def_Arm64v101_…`.
No other change.
-/

module

public import Definitions.Def_Arm64v101_AsmCore_Syscalls_Mm_Madvise
public import Definitions.Def_Arm64v101_Syscalls_Include_Uapi
public import Definitions.Def_Arm64v101_Syscalls_Mm_Mmap

/-!
# Linux Virtual Memory `madvise` Syscall (`Arm64.Trusted.Syscalls.Mm.Madvise`)

Linux AArch64 syscall number (`SYS_MADVISE = 233`), re-exports of `Mem.zeroNonFrozen`,
`Mem.madvFreeNonFrozen`, and `MADV_*` constants, and `State`-level adapter delegating to
`AsmCore.Syscalls.Mm.Madvise`.
-/

@[expose] public section

namespace Arm64

namespace Mem
export AsmCore.Mem (zeroNonFrozen madvFreeNonFrozen)
end Mem

export AsmCore (
  MADV_NORMAL MADV_RANDOM MADV_SEQUENTIAL MADV_WILLNEED MADV_DONTNEED MADV_FREE
  MADV_DONTFORK MADV_DOFORK MADV_MERGEABLE MADV_UNMERGEABLE
  MADV_HUGEPAGE MADV_NOHUGEPAGE MADV_DONTDUMP MADV_DODUMP MADV_WIPEONFORK MADV_KEEPONFORK
  MADV_COLD MADV_PAGEOUT MADV_POPULATE_READ MADV_POPULATE_WRITE
  MADV_DONTNEED_LOCKED MADV_COLLAPSE MADV_GUARD_INSTALL MADV_GUARD_REMOVE
)

/-- Linux AArch64 `__NR_madvise` (`233`, `include/uapi/asm-generic/unistd.h`). -/
def SYS_MADVISE : BitVec 64 := 233#64

/-- Deterministic `madvise(addr, len, advice)` (`SYS_MADVISE = 233`). -/
def execMadvise (s : State) : State :=
  liftHandler AsmCore.execMadvise s

/-- Relational `madvise(addr, len, advice)` (`SYS_MADVISE = 233`). -/
def execMadviseRel (s s' : State) : Prop :=
  liftRel AsmCore.execMadviseRel s s'

end Arm64
