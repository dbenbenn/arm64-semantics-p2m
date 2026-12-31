/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

/-
MODIFIED for prove2.me (republication of DeepMind's asm-verify v0.101.0, upstream
google-deepmind/code-verification commit f7d4b32a, file `asm-verify/Arm64/Trusted/Syscalls/Fs/Utimes.lean`):
every import renamed to its bundle `Definitions.Def_Arm64v101_…`.
No other change.
-/

module

public import Definitions.Def_Arm64v101_AsmCore_Syscalls_Fs_Utimes
public import Definitions.Def_Arm64v101_Syscalls_Include_Uapi

/-!
# Linux `utimensat` Syscall (`Arm64.Trusted.Syscalls.Fs.Utimes`)

Linux AArch64 syscall number (`SYS_UTIMENSAT = 88`), re-exports of `UTIME_NOW`, `UTIME_OMIT`, and
`isValidUtimeNsec`, and `State`-level adapter delegating to `AsmCore.Syscalls.Fs.Utimes`.
-/

@[expose] public section

namespace Arm64

/-- Linux AArch64 `__NR_utimensat` (`88`, `include/uapi/asm-generic/unistd.h:246`). -/
def SYS_UTIMENSAT : BitVec 64 := 88#64

export AsmCore (UTIME_NOW UTIME_OMIT isValidUtimeNsec)

/-- Execute `utimensat(dfd, pathname, times, flags)` (`SYS_UTIMENSAT = 88`). -/
def execUtimensat (s : State) : State :=
  applySyscallResult s (AsmCore.execUtimensat arm64Abi (arm64Args s) s.mem s.os)

end Arm64
