/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

/-
MODIFIED for prove2.me (republication of DeepMind's asm-verify v0.101.0, upstream
google-deepmind/code-verification commit f7d4b32a, file `asm-verify/AsmCore/Syscalls/Kernel/Time.lean`):
every import renamed to its bundle `Definitions.Def_Arm64v101_…`.
No other change.
-/

module

public import Definitions.Def_Arm64v101_AsmCore_Syscalls_Common

/-!
# Clock and Time Syscalls (`AsmCore.Syscalls.Kernel.Time`)

Trusted model of the Linux `clock_gettime` syscall (`kernel/time/posix-timers.c`,
`include/uapi/linux/time.h`), defining the 16-byte `struct timespec` encoder `encodeTimespec`
and relational `execClockGettimeRel`.
-/

@[expose] public section

namespace AsmCore

/-- 16-byte little-endian 64-bit Linux `struct timespec` (`tv_sec` at `+0`, `tv_nsec` at `+8`,
    matching `put_timespec64` in `kernel/time/time.c:89`). -/
def encodeTimespec (ts : Timespec) : List (BitVec 8) :=
  leBytes64 ts.sec ++ leBytes64 (BitVec.ofNat 64 ts.nsec.val)

/-- Relational `clock_gettime(clk_id, tp)` (`kernel/time/posix-timers.c:1150`):
    models `SYSCALL_DEFINE2(clock_gettime, ...)` for static POSIX clocks `0..7`
    (`CLOCK_REALTIME = 0` .. `CLOCK_BOOTTIME = 7`):
    - `[INTENTIONAL_SCOPE]`: if `clk.toNat > 7`, fails closed with
      `.Exception "unmodeled clock_gettime clockid"`;
    - if `!mem.canWrite tp 16`, returns `EFAULT_RET`;
    - `[INTENTIONAL_OVERAPPROX]`: non-deterministically selects any normalized `ts : Timespec`,
      writes the 16-byte little-endian `struct timespec` (`encodeTimespec ts`), and returns `0`.
      No monotonicity is assumed across successive calls. -/
def execClockGettimeRel (abi : SyscallAbi) (args : SyscallArgs) (mem : Memory)
    (os : LinuxOsState) (post : SyscallResult → Prop) : Prop :=
  let clk := args.a0.truncate 32
  let tp  := args.a1
  if clk.toNat > 7 then
    post (SyscallResult.trap mem os "unmodeled clock_gettime clockid")
  else if !decide (tp.toNat + TIMESPEC_SIZE ≤ abi.userVaLimit.toNat) then
    post (SyscallResult.retVal mem os EFAULT_RET)
  else if !mem.canWrite tp TIMESPEC_SIZE then
    if mem.canWrite tp 1 then
      post (SyscallResult.trap mem os "unmodeled clock_gettime partial-fault tp")
    else
      post (SyscallResult.retVal mem os EFAULT_RET)
  else
    ∃ ts : Timespec,
      post (SyscallResult.retVal (mem.writeBytes tp (encodeTimespec ts)) os 0#64)

namespace Syscall

/-- ISA-neutral dispatch table for the `Time` family (`clock_gettime`). -/
def timeTable (nrs : TimeNrs) : List (BitVec 64 × SyscallHandlerRel) :=
  [(nrs.clockGettime, execClockGettimeRel)]

end Syscall

end AsmCore
