/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

/-
MODIFIED for prove2.me (republication of DeepMind's asm-verify v0.101.0, upstream
google-deepmind/code-verification commit f7d4b32a, file `asm-verify/AsmCore/Syscalls/Fs/ReadWritev.lean`):
every import renamed to its bundle `Definitions.Def_Arm64v101_…`.
No other change.
-/

module

public import Definitions.Def_Arm64v101_AsmCore_Syscalls_Fs_ReadWrite

/-!
# Linux Vectored Read and Write Syscalls (`AsmCore.Syscalls.Fs.ReadWritev`)

Models Linux `readv` and `writev`, following `fs/read_write.c` (`do_readv`, `do_writev`,
`vfs_readv`, `vfs_writev`, `do_loop_readv_writev`) and `lib/iov_iter.c` (`import_iovec`,
`copy_iovec_from_user`). Vectored transfers execute `execRead` or `execWrite` sequentially across
the validated `struct iovec` segments.
-/

@[expose] public section

namespace AsmCore

/-- Maximum number of `struct iovec` segments per call (`UIO_MAXIOV = 1024`,
    `include/uapi/linux/uio.h:46`). -/
def UIO_MAXIOV : Nat := 1024

/-- Copy `n` 16-byte `struct iovec { void *iov_base; size_t iov_len; }` entries
    (`include/uapi/linux/uio.h:17-21`) starting at user address `vec`, in order, as `(base, len)`
    pairs (`lib/iov_iter.c` `copy_iovec_from_user`). On failure returns the final `SyscallResult`:
    - `-EFAULT` if an entry is not readable (`unsafe_get_user` fault);
    - `.Exception` if an entry is readable but lazily freed (see `Memory.canRead`);
    - `-EINVAL` if `iov_len` has its sign bit set (`(ssize_t)len < 0`).
    Entries are checked one at a time, so an earlier bad length wins over a later fault. -/
def readIovecs (mem : Memory) (os : LinuxOsState) (vec : BitVec 64) :
    Nat → Except SyscallResult (List (BitVec 64 × BitVec 64))
  | 0 => .ok []
  | n + 1 =>
    if !mem.allPerm (·.r) vec 16 then .error (SyscallResult.retVal mem os EFAULT_RET)
    else if !mem.canRead vec 16 then .error (SyscallResult.trap mem os "iovec read from lazy-free memory")
    else
      let base := mem.read64 vec
      let len := mem.read64 (vec + 8#64)
      if len.slt 0#64 then .error (SyscallResult.retVal mem os (-EINVAL))
      else (readIovecs mem os (vec + 16#64) n).map ((base, len) :: ·)

/-- Truncate an `iovec` list to at most `rem` total bytes, mirroring Linux `iov_iter_truncate`
    for `RLIMIT_FSIZE` clamping (`fs/read_write.c:1714-1740` `generic_write_check_limits`). -/
def truncateIovecs : List (BitVec 64 × BitVec 64) → Nat → List (BitVec 64 × BitVec 64)
  | [], _ => []
  | _, 0 => []
  | (base, len) :: rest, rem =>
    if len.toNat ≤ rem then
      (base, len) :: truncateIovecs rest (rem - len.toNat)
    else
      [(base, BitVec.ofNat 64 rem)]

/-- Transfer segments in order with `step` (`execRead` or `execWrite`), matching
    `fs/read_write.c:837-865` `do_loop_readv_writev`: each segment is one `step` call with
    `a1 := base` and `a2 := len`. The loop stops after a short transfer (`r < len`, returning
    `acc + r`) or a negative result `r` in the first segment (returning `r`). A `step` that leaves
    `.Running` ends the syscall in that status.
    - `[INTENTIONAL_SCOPE]`: A negative result after earlier segments transferred `acc > 0`
      bytes fails closed with `.Exception` (Linux `read_iter`/`write_iter` may return `acc`
      plus a partial count of the failing segment). -/
def execIovLoop (step : SyscallHandler) (abi : SyscallAbi) (args : SyscallArgs) :
    Memory → LinuxOsState → Nat → List (BitVec 64 × BitVec 64) → SyscallResult
  | mem, os, acc, [] => SyscallResult.retVal mem os (BitVec.ofNat 64 acc)
  | mem, os, acc, (base, len) :: rest =>
    let r := step abi { args with a1 := base, a2 := len } mem os
    match r.status with
    | .Running =>
      if r.ret.slt 0#64 then
        if acc = 0 then SyscallResult.retVal r.mem r.os r.ret
        else SyscallResult.trap r.mem r.os "vectored transfer failed after partial progress"
      else if r.ret.toNat < len.toNat then
        SyscallResult.retVal r.mem r.os (BitVec.ofNat 64 (acc + r.ret.toNat))
      else execIovLoop step abi args r.mem r.os (acc + r.ret.toNat) rest
    | _ => r

/-- Shared `readv(fd, vec, vlen)` (`isRead = true`, `step = execRead`) and
    `writev(fd, vec, vlen)` (`isRead = false`, `step = execWrite`) semantics
    (`fs/read_write.c:991` `vfs_readv`, `fs/read_write.c:1029` `vfs_writev`). Checks, in Linux
    order:
    1. Descriptor (`fdget_pos` `-EBADF`, `FMODE_READ`/`FMODE_WRITE` `-EBADF`): runs `step`
       with `a1 = a2 = 0` as a zero-length probe and keeps only its verdict; a non-`.Running`
       status fails closed with that status, and a negative result is returned except `-EISDIR`
       from a readable directory (`generic_read_dir` runs only in the transfer loop below).
    2. Segment count: `vlen` is truncated to `unsigned int` (`import_iovec`'s `nr_segs`);
       `nr_segs > UIO_MAXIOV` returns `-EINVAL`; `nr_segs = 0` returns `0`.
    3. iovec array: `vec + 16 * nr_segs > abi.userVaLimit.toNat` returns `-EFAULT`
       (`user_access_begin` `access_ok`), then entries are copied by `readIovecs`.
    4. Segment buffers: any `base + len > abi.userVaLimit.toNat` returns `-EFAULT` (`access_ok`).
    5. Zero total: returns `0` without a transfer (`if (!tot_len) goto out`).
    6. File position and `RLIMIT_FSIZE`: on `.localFile` / `.memfd` (or `.localDir` for `readv`),
       `offset + total > MAX_LFS_FILESIZE` returns `-EINVAL` (`rw_verify_area`), and `writev`
       enforces `rlimFsize` via `fsizeExceededResult` / `truncateIovecs`.
    7. Transfer: `execIovLoop`.
    - `[INTENTIONAL_SCOPE]`: Fails closed with `.Exception` when the total length exceeds
      `MAX_RW_COUNT` (Linux silently truncates the iovecs to `MAX_RW_COUNT` bytes), and on any
      descriptor `step` itself does not model. -/
def execRwvCommon (step : SyscallHandler) (isRead : Bool) (abi : SyscallAbi) (args : SyscallArgs)
    (mem : Memory) (os : LinuxOsState) : SyscallResult :=
  let vec := args.a1
  let nrSegs := (args.a2.truncate 32).toNat
  let vaLim := abi.userVaLimit.toNat
  -- `eventfd` rejects `count = 0` with `-EINVAL` in `read`/`write`, whereas `vfs_readv`/`vfs_writev`
  -- (`fs/read_write.c:1007-1056`) return `0` when total iovec length is `0` and support vectored I/O
  -- otherwise (`[INTENTIONAL_SCOPE]`: fail closed on non-zero `readv`/`writev` on `eventfd`).
  let isEventfd := match os.fs.lookupFd (args.a0.truncate 32) with
    | .ok (_, desc) => match desc.kind with | .eventfd _ => true | _ => false
    | _ => false
  if isEventfd then
    if nrSegs > UIO_MAXIOV then SyscallResult.retVal mem os (-EINVAL)
    else if nrSegs = 0 then SyscallResult.retVal mem os 0#64
    else if vec.toNat + 16 * nrSegs > vaLim then SyscallResult.retVal mem os EFAULT_RET
    else
      match readIovecs mem os vec nrSegs with
      | .error r => r
      | .ok segs =>
        let total := (segs.map fun p => p.2.toNat).sum
        if total > MAX_RW_COUNT then SyscallResult.trap mem os "iovec total exceeds MAX_RW_COUNT"
        else if segs.any (fun p => p.1.toNat + p.2.toNat > vaLim) then
          SyscallResult.retVal mem os EFAULT_RET
        else if total == 0 then SyscallResult.retVal mem os 0#64
        else SyscallResult.trap mem os "unmodeled readv/writev on eventfd"
  else
  let probe := step abi { args with a1 := 0#64, a2 := 0#64 } mem os
  match probe.status with
  | .Running =>
    let pr := probe.ret
    if pr.slt 0#64 && !(isRead && pr == -EISDIR) then SyscallResult.retVal mem os pr
    else if nrSegs > UIO_MAXIOV then SyscallResult.retVal mem os (-EINVAL)
    else if nrSegs = 0 then SyscallResult.retVal mem os 0#64
    else if vec.toNat + 16 * nrSegs > vaLim then SyscallResult.retVal mem os EFAULT_RET
    else
      match readIovecs mem os vec nrSegs with
      | .error r => r
      | .ok segs =>
        let total := (segs.map fun p => p.2.toNat).sum
        if total > MAX_RW_COUNT then SyscallResult.trap mem os "iovec total exceeds MAX_RW_COUNT"
        else if segs.any (fun p => p.1.toNat + p.2.toNat > vaLim) then
          SyscallResult.retVal mem os EFAULT_RET
        else if total = 0 then SyscallResult.retVal mem os 0#64
        else
          match os.fs.lookupFd (args.a0.truncate 32) with
          | .errno err => SyscallResult.retVal mem os (-err)
          | .trap msg  => SyscallResult.trap mem os msg
          | .ok (_, desc) =>
            let isRegBacked := desc.kind == .localFile || desc.kind == .memfd
            let posOverflow : Bool :=
              (isRegBacked || (isRead && desc.kind == .localDir)) &&
                decide (desc.offset + total > MAX_LFS_FILESIZE)
            if posOverflow then SyscallResult.retVal mem os (-EINVAL)
            else if !isRead && isRegBacked then
              match os.rlimits.rlimFsize with
              | some lim =>
                let pos := os.fs.writePos desc
                if decide (pos ≥ lim) then
                  fsizeExceededResult mem os
                else
                  execIovLoop step abi args mem os 0 (truncateIovecs segs (lim - pos))
              | none => execIovLoop step abi args mem os 0 segs
            else execIovLoop step abi args mem os 0 segs
  | _ => SyscallResult.halt mem os probe.status

/-- `readv(fd, vec, vlen)` (`fs/read_write.c:1163` `SYSCALL_DEFINE3(readv)`):
    `execRwvCommon` over `execRead`. -/
def execReadv (abi : SyscallAbi) (args : SyscallArgs) (mem : Memory) (os : LinuxOsState) : SyscallResult :=
  execRwvCommon execRead true abi args mem os

/-- `writev(fd, vec, vlen)` (`fs/read_write.c:1169` `SYSCALL_DEFINE3(writev)`):
    `execRwvCommon` over `execWrite`. -/
def execWritev (abi : SyscallAbi) (args : SyscallArgs) (mem : Memory) (os : LinuxOsState) : SyscallResult :=
  execRwvCommon execWrite false abi args mem os

end AsmCore
