/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

/-
MODIFIED for prove2.me (republication of DeepMind's asm-verify v0.101.0, upstream
google-deepmind/code-verification commit f7d4b32a, file `asm-verify/Arm64/Trusted/Syscalls/Kernel/Time.lean`):
every import renamed to its bundle `Definitions.Def_Arm64v101_…`.
No other change.
-/

module

public import Definitions.Def_Arm64v101_AsmCore_Syscalls_Kernel_Time
public import Definitions.Def_Arm64v101_Syscalls_Include_Uapi

/-!
# Clock and Time Syscalls (`Arm64.Trusted.Syscalls.Kernel.Time`)

Linux AArch64 syscall number (`SYS_CLOCK_GETTIME = 113`), re-export of `encodeTimespec`, and
`State`-level adapter delegating to `AsmCore.Syscalls.Kernel.Time`.
-/

@[expose] public section

namespace Arm64

/-- Linux AArch64 `__NR_clock_gettime` (`113`, `include/uapi/asm-generic/unistd.h`). -/
def SYS_CLOCK_GETTIME : BitVec 64 := 113#64

export AsmCore (encodeTimespec)

/-- Relational `clock_gettime(clk_id, tp)` (`SYS_CLOCK_GETTIME = 113`). -/
def execClockGettimeRel (s s' : State) : Prop :=
  AsmCore.execClockGettimeRel arm64Abi (arm64Args s) s.mem s.os (fun r => s' = applySyscallResult s r)

/-- Linux AArch64 syscall numbers for the `Time` family. -/
def arm64TimeNrs : AsmCore.TimeNrs where
  clockGettime := SYS_CLOCK_GETTIME

namespace Syscall

/-- Dispatch table for POSIX clock queries (`clock_gettime`). -/
def timeTable : List (BitVec 64 × SyscallRel) :=
  liftTable (AsmCore.Syscall.timeTable arm64TimeNrs)

/-- Syscall dispatch handler for `clock_gettime`. -/
def time : SyscallRel := dispatch timeTable

end Syscall

end Arm64
