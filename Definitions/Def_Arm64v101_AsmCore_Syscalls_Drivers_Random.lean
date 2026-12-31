/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

/-
MODIFIED for prove2.me (republication of DeepMind's asm-verify v0.101.0, upstream
google-deepmind/code-verification commit f7d4b32a, file `asm-verify/AsmCore/Syscalls/Drivers/Random.lean`):
every import renamed to its bundle `Definitions.Def_Arm64v101_…`.
No other change.
-/

module

public import Definitions.Def_Arm64v101_AsmCore_Syscalls_Common

/-!
# Entropy Syscalls (`AsmCore.Syscalls.Drivers.Random`)

Defines Linux `getrandom` `GRND_*` flag constants (`include/uapi/linux/random.h`) and relational
handler `execGetrandomRel` (`drivers/char/random.c`).
-/

@[expose] public section

namespace AsmCore

/-- Linux `getrandom` flags (`include/uapi/linux/random.h:47-49`). -/
def GRND_NONBLOCK   : BitVec 32 := 0x0001#32
def GRND_RANDOM     : BitVec 32 := 0x0002#32
def GRND_INSECURE   : BitVec 32 := 0x0004#32
def GRND_KNOWN_MASK : BitVec 32 := GRND_NONBLOCK ||| GRND_RANDOM ||| GRND_INSECURE

/-- Relational `getrandom(buf, count, flags)` (`drivers/char/random.c:1395`):
    - `flags` is `unsigned int` (`a2.truncate 32`): rejects bits outside `GRND_KNOWN_MASK` (`0x7`)
      and the mutually exclusive combination `GRND_INSECURE | GRND_RANDOM` (`0x6`) with `-EINVAL`.
    - Assumes an initialized kernel CRNG, so `GRND_NONBLOCK` never returns `-EAGAIN` and valid
      requests non-deterministically fill `count` arbitrary bytes.
    - `-EFAULT` when `count == 0` with `buf > abi.userVaLimit` (`import_ubuf` `access_ok`) or when
      `count > 0` and the first byte of `buf` is not writable.
    - `[INTENTIONAL_SCOPE]`: Fails closed with `.Exception` when `count > MAX_RW_COUNT`
      (`0x7ffff000`) and when `buf` is writable for a nonempty prefix but faults later. -/
def execGetrandomRel (abi : SyscallAbi) (args : SyscallArgs) (mem : Memory) (os : LinuxOsState)
    (post : SyscallResult → Prop) : Prop :=
  let buf   := args.a0
  let count := args.a1
  let flags := args.a2.truncate 32
  let vaLim := abi.userVaLimit.toNat
  if (flags &&& ~~~GRND_KNOWN_MASK) != 0#32 ||
      (flags &&& (GRND_RANDOM ||| GRND_INSECURE)) == (GRND_RANDOM ||| GRND_INSECURE) then
    post (SyscallResult.retVal mem os (-EINVAL))
  else if count.toNat > MAX_RW_COUNT then
    post (SyscallResult.trap mem os "unmodeled getrandom count > MAX_RW_COUNT (short read)")
  else if count == 0#64 then
    if !decide (buf.toNat ≤ vaLim) then
      post (SyscallResult.retVal mem os EFAULT_RET)
    else
      post (SyscallResult.retVal mem os 0#64)
  else if !mem.canWrite buf count.toNat then
    if !mem.canWrite buf 1 then
      post (SyscallResult.retVal mem os EFAULT_RET)
    else post (SyscallResult.trap mem os "unmodeled getrandom partial-fault short read")
  else
    ∃ bytes : List (BitVec 8), bytes.length = count.toNat ∧
      post (SyscallResult.retVal (mem.writeBytes buf bytes) os count)

namespace Syscall

/-- ISA-neutral dispatch table for the `Random` family (`getrandom`). -/
def randomTable (nrs : RandomNrs) : List (BitVec 64 × SyscallHandlerRel) :=
  [(nrs.getrandom, execGetrandomRel)]

end Syscall

end AsmCore
