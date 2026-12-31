/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

/-
MODIFIED for prove2.me (republication of DeepMind's asm-verify v0.101.0, upstream
google-deepmind/code-verification commit f7d4b32a, file `asm-verify/AsmCore/Linux/Effects.lean`):
every import renamed to its bundle `Definitions.Def_Arm64v101_…`.
No other change.
-/

module

public import Definitions.Def_Arm64v101_AsmCore_Memory
public import Definitions.Def_Arm64v101_AsmCore_Syscalls_Include_Abi

/-!
# ISA-Agnostic Execution Effect Traces (`AsmCore.Linux.Effects`)

- **Layer / Role**: `AsmCore` Trusted Computing Base (`Role::Spec`, `CoreInitOnly`, definitions
  only, 0 theorems). Imports **only** `AsmCore.Memory` and `AsmCore.Syscalls.Include.Abi`.
- **Purpose**: Shared minimal per-step effect-trace vocabulary (`SyscallEvent`, `Effect`),
  logical user-memory readers (`readLogicalWriteBuf`, `readLogicalCStringAux`,
  `readLogicalCBytesAux`, `readLogicalIovecsAux`, `readLogicalIovWriteBytes`, `iovTransferEvents`),
  and trace projections shared simultaneously by three properties:
  1. **Constant-time crypto** (`ctEffect?`, `ctTrace?`, `ctEffectEquiv`, `ctTraceEquiv`): fetched
     `pc`, conditional branch outcomes (`.branch`), memory read/write addresses and widths, non-DIT
     data observations (`.nonDit`), variable-latency integer division operands (`.divOp`), modeled
     syscall scalar arguments and dereferenced pointer metadata (`.svcObs`), external syscall
     metadata (with written output byte values erased), and fail-closed `.varTime` for unmodeled
     variable-latency steps.
  2. **Equivalence including external syscalls** (`syscallTrace`): logical per-syscall events
     (`SyscallEvent`) where physical pointers are replaced by pointed-to logical data.
  3. **Memory-access volume bounds** (`memAccessBytes`): total bytes read or written across
     `.memRead` and `.memWrite` events.
-/

set_option autoImplicit false

@[expose] public section

namespace AsmCore

/-! ## 1. Logical External Syscall Events (`SyscallEvent`) -/

/-- Logical record of an externally observable Linux syscall.
    Physical user-space pointers are erased and replaced with logical payloads on a per-syscall
    basis so plain equality `e₁ = e₂` captures logical syscall equivalence:
    - `write` / `pwrite64` / `sendto` / `recvfrom` record pointed-to logical bytes (not buffer
      addresses);
    - `read` / `pread64` / `fstat` / `statx` / `readlinkat` / `getdents64` / `clock_gettime` /
      `getrandom` record request lengths/metadata and return values;
    - path-taking syscalls (`openat`, `openat2`, `fchmodat`, `statx`, `readlinkat`, `mkdirat`,
      `unlinkat`, `symlinkat`, `renameat2`, `utimensat`) record dereferenced pathnames
      (or raw link target bytes for `symlinkat`);
    - process-internal syscalls (`brk`, `mmap`, `munmap`, `mprotect`, `mremap`, `madvise`,
      `set_tid_address`, `futex`, `getpid`, `gettid`, `sched_getaffinity`, signal setup) produce
      no external `SyscallEvent`. -/
inductive SyscallEvent where
  | read (fd : BitVec 32) (count : Nat) (ret : BitVec 64)
  | write (fd : BitVec 32) (data : Option (List (BitVec 8))) (ret : BitVec 64)
  | pread64 (fd : BitVec 32) (count : Nat) (pos : BitVec 64) (ret : BitVec 64)
  | openat (dfd : BitVec 32) (path : Option String) (flags mode : BitVec 32) (ret : BitVec 64)
  | close (fd : BitVec 32) (ret : BitVec 64)
  | lseek (fd : BitVec 32) (offset : BitVec 64) (whence : BitVec 32) (ret : BitVec 64)
  | fstat (fd : BitVec 32) (ret : BitVec 64)
  | clockGettime (clkId : BitVec 32) (ret : BitVec 64)
  | getrandom (count : Nat) (flags : BitVec 32) (ret : BitVec 64)
  | exit (code : BitVec 64)
  | signaled (sig : BitVec 7)
  | other (nr : BitVec 64) (ret : BitVec 64)
  | openat2 (dfd : BitVec 32) (path : Option String) (flags mode resolve : BitVec 64) (ret : BitVec 64)
  | pwrite64 (fd : BitVec 32) (data : Option (List (BitVec 8))) (pos : BitVec 64) (ret : BitVec 64)
  | ftruncate (fd : BitVec 32) (len : BitVec 64) (ret : BitVec 64)
  | fallocate (fd : BitVec 32) (mode : BitVec 32) (off len : BitVec 64) (ret : BitVec 64)
  | fchmod (fd : BitVec 32) (mode : BitVec 32) (ret : BitVec 64)
  | fchmodat (dfd : BitVec 32) (path : Option String) (mode : BitVec 32) (ret : BitVec 64)
  | statx (dfd : BitVec 32) (path : Option String) (flags mask : BitVec 32) (ret : BitVec 64)
  | readlinkat (dfd : BitVec 32) (path : Option String) (bufsiz : Nat) (ret : BitVec 64)
  | mkdirat (dfd : BitVec 32) (path : Option String) (mode : BitVec 32) (ret : BitVec 64)
  | unlinkat (dfd : BitVec 32) (path : Option String) (flags : BitVec 32) (ret : BitVec 64)
  | symlinkat (target : Option (List (BitVec 8))) (dfd : BitVec 32) (linkpath : Option String) (ret : BitVec 64)
  | renameat2 (olddfd : BitVec 32) (oldpath : Option String) (newdfd : BitVec 32) (newpath : Option String) (flags : BitVec 32) (ret : BitVec 64)
  | getdents64 (fd : BitVec 32) (count : Nat) (ret : BitVec 64)
  | fsync (fd : BitVec 32) (ret : BitVec 64)
  | utimensat (dfd : BitVec 32) (path : Option String) (times : Option (List (BitVec 8))) (flags : BitVec 32) (ret : BitVec 64)
  | ppoll (fds : Option (List (BitVec 32 × BitVec 16 × BitVec 16))) (timeout : Option (BitVec 64 × BitVec 64)) (ret : BitVec 64)
  | socket (domain sockType protocol : BitVec 32) (ret : BitVec 64)
  | connect (fd : BitVec 32) (peer : SockaddrIn) (sockType : SocketType) (ret : BitVec 64)
  | sendto (fd : BitVec 32) (data : Option (List (BitVec 8))) (flags : BitVec 32) (dest : Option SockaddrIn) (ret : BitVec 64)
  | recvfrom (fd : BitVec 32) (data : Option (List (BitVec 8))) (flags : BitVec 32) (truncated : Bool) (ret : BitVec 64)
  | setsockopt (fd : BitVec 32) (level optname : BitVec 32) (optval : Option (List (BitVec 8))) (ret : BitVec 64)
  | getsockopt (fd : BitVec 32) (level optname : BitVec 32) (ret : BitVec 64)
  | shutdown (fd : BitVec 32) (how : BitVec 32) (ret : BitVec 64)
  | umask (mask : BitVec 16) (ret : BitVec 64)
  | fchdir (fd : BitVec 32) (dir : Option FsPath) (ret : BitVec 64)
  deriving DecidableEq, Repr, Inhabited, BEq

/-! ## 2. Minimal Architectural Effect (`Effect`) -/

/-- Minimal effect event emitted by one architectural `Step` transition, shared simultaneously by
    constant-time noninterference (`ctTraceEquiv`), observational syscall equivalence
    (`syscallTrace`), and memory-access volume bounds (`memAccessBytes`). Parameterized by the
    architecture's integer-division width tag `DivW`. -/
inductive Effect (DivW : Type) where
  /-- Instruction fetched at `pc` (records dynamic control flow). -/
  | pc (addr : BitVec 64)
  /-- Conditional branch outcome (`true` = taken, `false` = fallthrough), recorded explicitly so
      a conditional branch targeting the fallthrough address (`pc + 4`) still exposes its condition
      to `ctTraceEquiv`. Ignored by `syscallTrace` and `memAccessBytes`. -/
  | branch (taken : Bool)
  /-- Memory read of `bytes` contiguous bytes at `addr` (CPU load or kernel `copy_from_user`). -/
  | memRead (addr : BitVec 64) (bytes : Nat)
  /-- Memory write of `bytes` contiguous bytes at `addr` (CPU store or kernel `copy_to_user`). -/
  | memWrite (addr : BitVec 64) (bytes : Nat)
  /-- Non-DIT data observation: records data values (source register values, read-modify-write
      destination values, flags, or loaded/stored memory words) accessed without hardware
      data-independent timing guarantees. Retained by `ctTraceEquiv`; ignored by `syscallTrace`
      and `memAccessBytes`. -/
  | nonDit (vals : List (BitVec 64))
  /-- Variable-latency integer division: records division width tag, signedness, and width-masked
      `(rn, rm)` operands so public-operand division compares equal while differing operands or
      opcodes fail `ctTraceEquiv`. Retained by `ctTraceEquiv`; ignored by `syscallTrace` and
      `memAccessBytes`. -/
  | divOp (w : DivW) (signed : Bool) (rn rm : BitVec 64)
  /-- Variable-time / unmodeled-timing execution (floating-point ops, or syscalls whose timing or
      dereferenced inputs are not modeled for constant-time). Scoped strictly to timing:
      `ctTraceEquiv` fails closed (`.varTime` never compares equivalent to any effect, including
      itself), while `syscallTrace` and `memAccessBytes` ignore it. -/
  | varTime
  /-- Constant-time-observable syscall metadata for a modeled syscall: syscall number `nr` plus
      the syscall's actual scalar arguments (and dereferenced pointer metadata where applicable,
      never only an un-dereferenced input pointer). Retained by `ctTraceEquiv`; ignored by
      `syscallTrace` and `memAccessBytes`. -/
  | svcObs (nr : BitVec 64) (vals : List (BitVec 64))
  /-- Externally observable logical Linux syscall event (physical pointers erased). -/
  | syscall (ev : SyscallEvent)
  deriving DecidableEq, Repr, Inhabited, BEq

/-! ## 3. Logical User-Memory Readers for Syscall Effects -/

/-- Read a logical write buffer `[buf, buf + min count MAX_RW_COUNT)` from `m`, or `none` if
    outside `vaLimit` or not readable. -/
def readLogicalWriteBuf {V : Type} [VmMeta V] (vaLimit : Nat) (m : Mem V)
    (buf count : BitVec 64) : Option (List (BitVec 8)) :=
  let count' := min count.toNat MAX_RW_COUNT
  if decide (buf.toNat + count' > vaLimit) then none
  else if m.canRead buf count' then some (m.readBytes buf count')
  else none

/-- Read a NUL-terminated pathname string (up to `fuel` bytes) from `m`, or `none` on fault. -/
def readLogicalCStringAux {V : Type} [VmMeta V] (m : Mem V) (ptr : BitVec 64) :
    Nat → List Char → Option String
  | 0, _ => none
  | fuel + 1, acc =>
    if !m.canRead ptr 1 then none
    else
      let b := m.read8 ptr
      if b == 0#8 then some (String.ofList acc.reverse)
      else readLogicalCStringAux m (ptr + 1#64) fuel (Char.ofNat b.toNat :: acc)

/-- Count the number of readable bytes scanned by a bounded NUL-terminated string read
    (`strndup_user` / `readAnonVmaNameAux`) starting at `ptr` for up to `fuel` bytes:
    stops at the first unreadable byte (0 bytes counted for the faulting byte) or after the
    first NUL byte (inclusive), returning `fuel` when all `fuel` bytes are readable and non-NUL. -/
def readLogicalCStringLen {V : Type} [VmMeta V] (m : Mem V) (ptr : BitVec 64) : Nat → Nat
  | 0 => 0
  | fuel + 1 =>
    if !m.canRead ptr 1 then 0
    else if m.read8 ptr == 0#8 then 1
    else 1 + readLogicalCStringLen m (ptr + 1#64) fuel

/-- Read a NUL-terminated raw byte sequence (up to `fuel` bytes) from `m`, or `none` on fault. -/
def readLogicalCBytesAux {V : Type} [VmMeta V] (m : Mem V) (ptr : BitVec 64) :
    Nat → List (BitVec 8) → Option (List (BitVec 8))
  | 0, _ => none
  | fuel + 1, acc =>
    if !m.canRead ptr 1 then none
    else
      let b := m.read8 ptr
      if b == 0#8 then some acc.reverse
      else readLogicalCBytesAux m (ptr + 1#64) fuel (b :: acc)

/-- Read `n` 16-byte `struct iovec` entries `(base, len)` from `m`. -/
def readLogicalIovecsAux {V : Type} [VmMeta V] (m : Mem V) (vec : BitVec 64) :
    Nat → Option (List (BitVec 64 × BitVec 64))
  | 0 => some []
  | n + 1 =>
    if !m.canRead vec 16 then none
    else
      let base := m.read64 vec
      let len := m.read64 (vec + 8#64)
      if len.slt 0#64 then none
      else (readLogicalIovecsAux m (vec + 16#64) n).map ((base, len) :: ·)

/-- Concatenate the pointed-to bytes of a `writev` iovec array from `m`. -/
def readLogicalIovWriteBytes {V : Type} [VmMeta V] (vaLimit : Nat) (m : Mem V) :
    List (BitVec 64 × BitVec 64) → Option (List (BitVec 8))
  | [] => some []
  | (base, len) :: rest =>
    match readLogicalWriteBuf vaLimit m base len, readLogicalIovWriteBytes vaLimit m rest with
    | some bs, some bss => some (bs ++ bss)
    | _, _ => none

/-- Concatenate at most `rem` pointed-to bytes of a `writev` iovec array from `m`, stopping once
    `rem = 0` so partial `writev` returns never read past the transferred prefix. -/
def readLogicalIovWriteBytesN {V : Type} [VmMeta V] (vaLimit : Nat) (m : Mem V) :
    List (BitVec 64 × BitVec 64) → Nat → Option (List (BitVec 8))
  | _, 0 => some []
  | [], _ => some []
  | (base, len) :: rest, rem =>
    let n := min len.toNat rem
    match readLogicalWriteBuf vaLimit m base (BitVec.ofNat 64 n),
          readLogicalIovWriteBytesN vaLimit m rest (rem - n) with
    | some bs, some bss => some (bs ++ bss)
    | _, _ => none

/-- Per-segment kernel memory read/write events for `readv` (`isWrite = true`, kernel writes user
    buffers) or `writev` (`isWrite = false`, kernel reads user buffers) transferring `rem` bytes. -/
def iovTransferEvents {DivW : Type} (isWrite : Bool) :
    List (BitVec 64 × BitVec 64) → Nat → List (Effect DivW)
  | _, 0 => []
  | [], _ => []
  | (base, len) :: rest, rem =>
    let n := min len.toNat rem
    let ev := if n > 0 then [if isWrite then .memWrite base n else .memRead base n] else []
    ev ++ iovTransferEvents isWrite rest (rem - n)

/-! ## 4. Projections: Constant-Time, External Syscalls, & Memory-Access Bounds -/

/-- Constant-time projection of a single `Effect`: returns `none` for `.varTime` execution,
    erases payload byte values in `.syscall (.write ...)`, `.syscall (.pwrite64 ...)`,
    `.syscall (.sendto ...)`, and `.syscall (.recvfrom ...)`, and retains every `pc`, `branch`,
    `memRead`, `memWrite`, `nonDit`, `divOp`, `svcObs`, and syscall metadata/length. -/
def ctEffect? {DivW : Type} : Effect DivW → Option (Effect DivW)
  | .varTime => none
  | .syscall (.write fd (some bs) ret) =>
      some (.syscall (.write fd (some (List.replicate bs.length 0#8)) ret))
  | .syscall (.pwrite64 fd (some bs) pos ret) =>
      some (.syscall (.pwrite64 fd (some (List.replicate bs.length 0#8)) pos ret))
  | .syscall (.sendto fd (some bs) flags dest ret) =>
      some (.syscall (.sendto fd (some (List.replicate bs.length 0#8)) flags dest ret))
  | .syscall (.recvfrom fd (some bs) flags trunc ret) =>
      some (.syscall (.recvfrom fd (some (List.replicate bs.length 0#8)) flags trunc ret))
  | e => some e

/-- Constant-time projection of an effect trace: `some tr'` iff every event has known timing
    leakage, and `none` if any event is `.varTime`. -/
def ctTrace? {DivW : Type} (tr : List (Effect DivW)) : Option (List (Effect DivW)) :=
  tr.mapM ctEffect?

/-- Constant-time equivalence of two single effects (a partial equivalence relation):
    `.varTime` never compares equivalent to any effect, including itself. -/
def ctEffectEquiv {DivW : Type} (e₁ e₂ : Effect DivW) : Prop :=
  ∃ e, ctEffect? e₁ = some e ∧ ctEffect? e₂ = some e

/-- Constant-time equivalence of two effect traces (a partial equivalence relation):
    both traces have zero `.varTime` events (`ctTrace? = some _`) and identical projections.
    Any trace containing `.varTime` is unrelated to every trace, including itself. -/
def ctTraceEquiv {DivW : Type} (tr₁ tr₂ : List (Effect DivW)) : Prop :=
  ∃ t, ctTrace? tr₁ = some t ∧ ctTrace? tr₂ = some t

/-- Logical external syscall trace projected from `tr`. -/
def syscallTrace {DivW : Type} (tr : List (Effect DivW)) : List SyscallEvent :=
  tr.filterMap fun
    | .syscall ev => some ev
    | _ => none

/-- Total bytes read or written across `.memRead` and `.memWrite` events in `tr`. -/
def memAccessBytes {DivW : Type} (tr : List (Effect DivW)) : Nat :=
  tr.foldl (fun acc e => match e with | .memRead _ n | .memWrite _ n => acc + n | _ => acc) 0

end AsmCore

end
