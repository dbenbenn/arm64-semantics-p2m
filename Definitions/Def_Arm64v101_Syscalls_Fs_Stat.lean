/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

/-
MODIFIED for prove2.me (republication of DeepMind's asm-verify v0.101.0, upstream
google-deepmind/code-verification commit f7d4b32a, file `asm-verify/Arm64/Trusted/Syscalls/Fs/Stat.lean`):
every import renamed to its bundle `Definitions.Def_Arm64v101_…`.
No other change.
-/

module

public import Definitions.Def_Arm64v101_AsmCore_Syscalls_Fs_Stat
public import Definitions.Def_Arm64v101_Syscalls_Include_Uapi

/-!
# Linux `fstat`, `statx`, `readlinkat`, `fchmod`, & `fchmodat` Syscalls (`Arm64.Trusted.Syscalls.Fs.Stat`)

Linux AArch64 syscall numbers (`SYS_FCHMOD = 52`, `SYS_FCHMODAT = 53`, `SYS_READLINKAT = 78`,
`SYS_FSTAT = 80`, `SYS_STATX = 291`), re-exports of `STATX_BASIC_STATS` / `encodeStatx`, and
`State`-level adapters delegating to `AsmCore.Syscalls.Fs.Stat`.
-/

@[expose] public section

namespace Arm64

/-- Linux AArch64 `__NR_fchmod` (`52`, `include/uapi/asm-generic/unistd.h:150`). -/
def SYS_FCHMOD : BitVec 64 := 52#64

/-- Linux AArch64 `__NR_fchmodat` (`53`, `include/uapi/asm-generic/unistd.h:152`). -/
def SYS_FCHMODAT : BitVec 64 := 53#64

/-- Linux AArch64 `__NR_readlinkat` (`78`, `include/uapi/asm-generic/unistd.h:206`). -/
def SYS_READLINKAT : BitVec 64 := 78#64

/-- Linux AArch64 `__NR_newfstatat` (`79`, `include/uapi/asm-generic/unistd.h:211,892`). -/
def SYS_NEWFSTATAT : BitVec 64 := 79#64

/-- Linux AArch64 `__NR_fstat` (`80`, `include/uapi/asm-generic/unistd.h`). -/
def SYS_FSTAT : BitVec 64 := 80#64

/-- Linux AArch64 `__NR_statx` (`291`, `include/uapi/asm-generic/unistd.h:699`). -/
def SYS_STATX : BitVec 64 := 291#64

export AsmCore (DEV_URANDOM_MODE DEV_URANDOM_RDEV encodeGenericDevStat STATX_BASIC_STATS encodeStatx)

/-- Execute `newfstatat(dfd, pathname, statbuf, flags)` (`SYS_NEWFSTATAT = 79`). -/
def execNewfstatat (s : State) : State :=
  liftHandler AsmCore.execNewfstatat s

/-- Execute `fstat(fd, statbuf)` (`SYS_FSTAT = 80`). -/
def execFstat (s : State) : State :=
  applySyscallResult s (AsmCore.execFstat arm64Abi (arm64Args s) s.mem s.os)

/-- Execute `statx(dfd, pathname, flags, mask, statxbuf)` (`SYS_STATX = 291`). -/
def execStatx (s : State) : State :=
  applySyscallResult s (AsmCore.execStatx arm64Abi (arm64Args s) s.mem s.os)

/-- Relational `readlinkat(dfd, pathname, buf, bufsiz)` (`SYS_READLINKAT = 78`). -/
def execReadlinkatRel (s s' : State) : Prop :=
  AsmCore.execReadlinkatRel arm64Abi (arm64Args s) s.mem s.os (fun r => s' = applySyscallResult s r)

/-- Execute `fchmod(fd, mode)` (`SYS_FCHMOD = 52`). -/
def execFchmod (s : State) : State :=
  applySyscallResult s (AsmCore.execFchmod arm64Abi (arm64Args s) s.mem s.os)

/-- Execute `fchmodat(dfd, pathname, mode)` (`SYS_FCHMODAT = 53`). -/
def execFchmodat (s : State) : State :=
  applySyscallResult s (AsmCore.execFchmodat arm64Abi (arm64Args s) s.mem s.os)

end Arm64
