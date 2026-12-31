/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

/-
MODIFIED for prove2.me (republication of DeepMind's asm-verify v0.101.0, upstream
google-deepmind/code-verification commit f7d4b32a, file `asm-verify/AsmCore/Syscalls/Stdio.lean`):
every import renamed to its bundle `Definitions.Def_Arm64v101_…`.
No other change.
-/

module

public import Definitions.Def_Arm64v101_AsmCore_Syscalls_Common
public import Definitions.Def_Arm64v101_AsmCore_Syscalls_Fs_ReadWrite
public import Definitions.Def_Arm64v101_AsmCore_Syscalls_Fs_ReadWritev
public import Definitions.Def_Arm64v101_AsmCore_Syscalls_Kernel_Exit

/-!
# ISA-Neutral `Stdio` Syscall Tables (`AsmCore.Syscalls.Stdio`)

Per-family ISA-neutral dispatch tables for `write` (`stdioWriteTable`) and
`read`/`write`/`readv`/`writev`/`exit`/`exit_group` (`stdioTable`), scoped strictly to stream I/O
and exit handlers so non-allocator specifications never pull in `Mm/` constants.
-/

@[expose] public section

namespace AsmCore.Syscall

/-- ISA-neutral dispatch table permitting only `write`. -/
def stdioWriteTable (nrs : StdioNrs) : List (BitVec 64 × SyscallHandlerRel) :=
  [(nrs.write, SyscallHandlerRel.ofFn execWrite)]

/-- ISA-neutral dispatch table for stream I/O and process exit (`read`, `write`, `readv`,
    `writev`, `exit`, `exit_group`). -/
def stdioTable (nrs : StdioNrs) : List (BitVec 64 × SyscallHandlerRel) :=
  [(nrs.read,      execReadRel),
   (nrs.write,     SyscallHandlerRel.ofFn execWrite),
   (nrs.readv,     SyscallHandlerRel.ofFn execReadv),
   (nrs.writev,    SyscallHandlerRel.ofFn execWritev),
   (nrs.exit,      SyscallHandlerRel.ofFn execExit),
   (nrs.exitGroup, SyscallHandlerRel.ofFn execExit)]

end AsmCore.Syscall
