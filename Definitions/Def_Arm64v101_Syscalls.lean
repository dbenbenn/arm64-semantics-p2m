/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

/-
MODIFIED for prove2.me (republication of DeepMind's asm-verify v0.101.0, upstream
google-deepmind/code-verification commit f7d4b32a, file `asm-verify/Arm64/Trusted/Syscalls.lean`):
every import renamed to its bundle `Definitions.Def_Arm64v101_…`.
No other change.
-/

module

public import Definitions.Def_Arm64v101_Linux_Program
public import Definitions.Def_Arm64v101_Syscalls_Include_Uapi
public import Definitions.Def_Arm64v101_Syscalls_Stdio
public import Definitions.Def_Arm64v101_Syscalls_FileIo
public import Definitions.Def_Arm64v101_Syscalls_Fs_Select
public import Definitions.Def_Arm64v101_Syscalls_Fs_Eventpoll
public import Definitions.Def_Arm64v101_Syscalls_Alloc
public import Definitions.Def_Arm64v101_Syscalls_Kernel_Signal
public import Definitions.Def_Arm64v101_Syscalls_Kernel_Time
public import Definitions.Def_Arm64v101_Syscalls_Drivers_Random
public import Definitions.Def_Arm64v101_Syscalls_Kernel_Fork
public import Definitions.Def_Arm64v101_Syscalls_Kernel_Sys
public import Definitions.Def_Arm64v101_Syscalls_Net

/-!
# Linux AArch64 Syscall Families Umbrella (`Arm64.Trusted.Syscalls`)

- **Layer / Role**: `Arm64` Trusted Computing Base (`Role::Spec`, definitions only, 0 theorems).
- **Purpose & Key Exports**: Re-exports the modular Linux AArch64 syscall families under
  `Arm64/Trusted/Syscalls/` (`Include/Uapi`, `Stdio`, `FileIo`, `Fs/Select`, `Fs/Eventpoll`,
  `Alloc`, `Kernel/Signal`, `Kernel/Time`, `Drivers/Random`, `Kernel/Sys`, `Net`) and defines the
  empty bundle `Syscall.none`, the full 64-entry dispatch table `Syscall.standardTable`, and
  `Syscall.standard`.
- **When to read**: Read `Arm64/Trusted/Syscalls/README.md` to pick the minimal bundle for a
  specification (`Syscall.none`, `Syscall.stdioCli`, `Syscall.fileIo`, ...) so unused syscall families
  stay outside the theorem statement's transitive constant closure.
-/

@[expose] public section

namespace Arm64

namespace Syscall

/-- Empty dispatch table: every `SVC #0` fails closed with `.Exception "unmodeled syscall (svc)"`. -/
def none : SyscallRel := dispatch []

/-- Dispatch table combining virtual-memory allocator syscalls (`allocTable`) with
    `SYS_getrandom` (`randomTable`), excluding stdio, filesystem, and network syscalls. -/
def allocRandTable : List (BitVec 64 × SyscallRel) :=
  allocTable ++ randomTable

/-- Bundle permitting virtual-memory allocator syscalls and `SYS_getrandom` (`7` syscalls). -/
def allocRand : SyscallRel := dispatch allocRandTable

/-- Complete 64-syscall Linux AArch64 dispatch table combining all modeled families. -/
def standardTable : List (BitVec 64 × SyscallRel) :=
  stdioTable ++ fileIoOnlyTable ++ pollTable ++ eventpollTable ++ allocTable ++ signalsTable ++
    timeTable ++ randomTable ++ miscTable ++ netTable

/-- Full modeled Linux AArch64 syscall relation (`64` syscalls across `Stdio`, `FileIo`, `Poll`,
    `Eventpoll`, `Alloc`, `Signals`, `Time`, `Random`, `Misc`, and `Net`). -/
def standard : SyscallRel := dispatch standardTable

end Syscall

/-- Default Linux hook-free `Program` configured with relational `Syscall.standard` and
    multi-threaded Linux syscalls enabled. -/
def Program.linux : Program := { svc := Syscall.standard, threading := .multiThread }

end Arm64
