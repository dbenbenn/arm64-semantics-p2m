/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

/-
MODIFIED for prove2.me (republication of DeepMind's asm-verify v0.101.0, upstream
google-deepmind/code-verification commit f7d4b32a, file `asm-verify/Arm64/Trusted/Syscalls/Fs/Select.lean`):
every import renamed to its bundle `Definitions.Def_Arm64v101_…`.
No other change.
-/

module

public import Definitions.Def_Arm64v101_AsmCore_Syscalls_Fs_Select
public import Definitions.Def_Arm64v101_Syscalls_Include_Uapi

/-!
# Linux `ppoll` Syscall (`Arm64.Trusted.Syscalls.Fs.Select`)

Linux AArch64 syscall number (`SYS_PPOLL = 73`), re-exports of `POLL*` flags and `ppoll` helpers,
and `State`-level relational adapter delegating to `AsmCore.Syscalls.Fs.Select`.
-/

@[expose] public section

namespace Arm64

/-- Linux AArch64 `__NR_ppoll` (`73`, `include/uapi/asm-generic/unistd.h`). -/
def SYS_PPOLL : BitVec 64 := 73#64

export AsmCore (
  POLLIN POLLOUT POLLERR POLLHUP POLLNVAL
  evalPpollEntries allPpollReventsWritable anyPpollReventsWritable
  writePollRevents ValidPollRevents
)

/-- Relational `ppoll(ufds, nfds, tsp, sigmask, sigsetsize)` (`SYS_PPOLL = 73`). -/
def execPpollRel (s s' : State) : Prop :=
  AsmCore.execPpollRel arm64Abi (arm64Args s) s.mem s.os (fun r => s' = applySyscallResult s r)

/-- Linux AArch64 syscall numbers for the `Poll` family. -/
def arm64PollNrs : AsmCore.PollNrs where
  ppoll := SYS_PPOLL

namespace Syscall

/-- Single-entry dispatch table for `ppoll` (`73`). -/
def pollTable : List (BitVec 64 × SyscallRel) :=
  liftTable (AsmCore.Syscall.pollTable arm64PollNrs)

/-- Bundle permitting `ppoll` (`73`) for deterministic zero-timeout standard-descriptor probing,
    relational `nfds = 0` finite-timeout sleeps, and relational polling over pollable sockets. -/
def poll : SyscallRel := dispatch pollTable

end Syscall

end Arm64
