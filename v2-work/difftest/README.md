# Differential testing of semantics v1 and v2

One instruction, several executions: v2 in Lean (`Arm64.V2.decode E` then
`Arm64.V2.execDecoded cpu {} d s`; with `E` = `empty` this is v1's decoder and evaluator),
qemu-user 10.2.4 (`qemu-aarch64 -cpu max` or another model), Unicorn 2.1.4 (`UC_CPU_ARM64_MAX`, a
QEMU 5 base), Sail-ARM v9.4 under Isla (`--backends sail`, see `../sailcheck`) and a real CPU
(`--backends device`, over adb or ssh). Every architectural register is compared after the step:
X0-X30, SP, PC, NZCV, V0-V31, FPSR (the bits v1 models, `fpsrMask` = 0x0800009f), TPIDR_EL0, and
every changed byte of a two-page memory region. FPCR is 0 on all sides.

Results: `RESULTS.md` (v1's SIMD/crypto classes and the v2 groups), `RESULTS-base.md` (v1's
general-purpose instruction set, branches included).

## Pieces

| file | what |
|---|---|
| `../../V2Tests/DiffStep.lean` | Lean executable `diffstep` (lake target in `lakefile.toml`). Reads cases on stdin, prints the state after one v2 step. `diffstep <ext>` with `<ext>` one of `empty`, `simdScalar`, `simdElem`, `simdLane`, `cryptoSm`, `isa`; `--hwcap H H2 [MIDR]` runs on that CPU instead of `Cpu.full`, `--midr M` on `Cpu.full M`; `--decode` reads hex words and prints `b` (v1 decodes), `1` (v1 rejects, the extension decodes) or `0`. A new extension is one `import` plus one row of `exts`. |
| `qemu/runner.c`, `qemu/tramp.S`, `qemu/build.sh` | Static aarch64-linux-musl program (built with zig), run under `qemu-aarch64` or natively on a device. Executes the word at the case's PC and reports the PC after the step (below). `runner --hwcap` prints `AT_HWCAP AT_HWCAP2 MIDR_EL1`; `runner [--pac-off] --info` also the enabled pointer-authentication keys; `--pac-off` disables them (`PR_PAC_SET_ENABLED_KEYS`). |
| `difftest.py` | Case generator, the backends (qemu, unicorn, sail, device), the comparison, minimal-reproducer reduction, report. |
| `runbase.sh`, `rundevice-base.sh` | The base-ISA runs of `RESULTS-base.md` (qemu + Unicorn), and the same on a real device. |
| `fakedevice/` | Fake `adb`, `ssh` and `scp` that run the device's commands under qemu-aarch64 (`FAKEDEV_CPU`, default cortex-a72): tests the device backend without a device. |
| `gating.py` | Feature gating per QEMU CPU model (below). |
| `runfocus.sh` | Targeted FP and SM3/SM4 runs on the forms written from memory of the ASL. |
| `sm4_sbox.py` | SM4E driven through all 256 S-box entries at every byte position. |
| `rungroups.sh` | The broad run of every group (`N`, `SEED`, `DT_GROUPS` override). |
| `results/` | Reports (`.txt`) and counts (`.json`) of the runs listed in `RESULTS.md`. |

## Build

```
cd ~/claude/arm64-semantics-p2m && lake build diffstep     # Lean side (~1 min the first time)
v2-work/difftest/qemu/build.sh                             # qemu runner (needs zig 0.16 from /nix/store)
```

## Run

```
cd v2-work/difftest
python3 difftest.py run --spec v1 --base-only -n 40000 --out results/v1-validation.txt   # v1 classes
python3 difftest.py run --ext simdElem --space simd -n 20000 --out results/simdElem.txt  # one group
python3 difftest.py run --ext simdScalar --space simd --mnemonics frecpe,frsqrte --vmode fp -n 20000
python3 difftest.py one --ext empty 4e284820 0d400020                                     # a few words
python3 gating.py --out results/gating.md
./rungroups.sh
```

Options: `--spec` takes `v1` (the v1 validation classes), comma-separated `mask/value` or single
words in hex, or a file of them; `--base-only` keeps only words v1 decodes; `--space simd` samples
the AdvSIMD, FP, crypto and SIMD load/store encoding spaces uniformly and keeps the words the chosen
extension decodes and v1 rejects (`diffstep --decode`), then picks round-robin over instruction
forms (llvm-mc mnemonic plus operand shapes) so every form the decoder accepts is covered;
`--mnemonics` restricts that to some mnemonics; `--vmode fp` fills each case's V registers with one
FP lane width and mostly special values; `--backends qemu,unicorn` (either or both); `--cpu` the
qemu CPU model (other than `max`, v2 then runs on a `Cpu` with that model's AT_HWCAP bits, so
feature gating is compared word by word); `--reduce K` reduces at most K examples per backend; `--seed`.

## The runner: PC after the step

The trampoline lives at 0x2c7a6c3000 (code page read-only), out of reach of every PC-relative
instruction at the test PCs and of the sums of edge values a load or store can form.
For each case the runner maps a code region of three pages around the case's PC: two pages filled
with zero words (`UDF #0`) holding the test word, read-only and executable while it runs, and a
non-executable page after them. Base-ISA cases default to PC 0x4b5c3d2800 (SIMD cases 0x300000800),
an address no sum of edge values forms. It
jumps to a pad just before the test word (`ldr x9, <slot>`, which loads the test's x9; for a
store-exclusive at a readable, aligned address also a load-exclusive of the same size at the same
address, which arms the exclusive monitor the way a real LL/SC loop does; Unicorn gets the same
load-exclusive first). After the test word, the next instruction fetch traps
wherever the PC went: `UDF` on the code pages (SIGILL), a non-executable or unmapped page (SIGSEGV
with the PC at the target), a misaligned PC (SIGBUS), or, for a branch to itself, a 200 ms
virtual-time timer (SIGVTALRM). The handler sees a PC other than the test word's, records it as the
landing PC, and resumes at the save stub with every register as the instruction left it (X30 of
BL/BLR included). A signal at the test word's own PC is a fault of the instruction. So `ok` always
comes with the PC after the step, for sequential instructions (PC + 4) and branches alike; the cases'
PC can be anything the region fits at (`pc_ok` in difftest.py). Branch targets at PC - 4 to PC - 12
(the pad, up to three words) are never generated, nor BLR X30 to itself (not idempotent under the
loop timer).

Lean reports `s.pc` after the step; Sail reports `_PC` when `__BranchTaken`, else PC + 4; Unicorn
stops after one instruction (a fetch fault away from the test word is the landing).

## Against Arm's specification

`--backends sail` runs Sail-ARM (Arm's ASL, Armv9.4) under Isla (`../sailcheck`: `tools/setup.sh`
builds it; its RESULTS.md has the v2 runs and the oracle's configuration). `../sailcheck/difftest/`
keeps its scripts; its `difftest.py` is a shim that loads this file.

## On a real device

`--backends device` runs the same static runner natively on an AArch64 Linux or Android device. v2
is gated with the device's own `AT_HWCAP`/`AT_HWCAP2` and runs with its `MIDR_EL1` (read by
`runner --hwcap` on the device), so SIGILLs are compared too. Two transports:

- adb (default): `adb push` to `/data/local/tmp`, then `adb shell -T`. `ADB_SERIAL` picks the device,
  `ADB` overrides the adb binary.
- ssh: `DEVICE_SSH=user@host` (`scp` to `/tmp`, or `DEVICE_DIR`, then `ssh host /tmp/difftest-runner`;
  `SSH`/`SCP` override the binaries; key authentication, `BatchMode=yes`). For a Raspberry Pi or any
  Linux board.

`--pac off` makes the runner disable the pointer-authentication keys first (v1's configuration).

```
ADB_SERIAL=100.x.y.z:PORT python3 difftest.py run --ext isa --space simd -n 20000 --backends device --out results/device-isa.txt
ADB_SERIAL=100.x.y.z:PORT ./rundevice-base.sh                     # the base-ISA runs, results/device-base-*
DEVICE_SSH=pi@raspberrypi NAME=pi ./rundevice-base.sh             # the same on a Linux board, results/pi-base-*
```

Both transports were tested with `fakedevice/` (qemu-aarch64 `-cpu cortex-a72` behind fake
`adb`/`ssh`/`scp`): `FAKEDEV_ROOT=/tmp/fd ADB=$PWD/fakedevice/adb ADB_SERIAL=x python3 difftest.py run
--space base-branch -n 2000 --backends device --pac off` and the same with `SSH=$PWD/fakedevice/ssh
SCP=$PWD/fakedevice/scp DEVICE_SSH=pi@fake`.

## Cases

Random state, with edge values: X registers are a pointer into the memory window (35%), an integer
edge value (0, 1, all-ones, sign bits, ...) or random; SP is a 16-byte-aligned pointer into the
window; NZCV random; FPSR 0 or random masked bits; each V register random, all-zeros/all-ones, or
lanes of 8/16/32/64 bits drawn from integer edges, FP specials (±0, ±inf, quiet and signalling
NaNs, smallest and largest subnormals, largest normal, ±1.0 and neighbours) and random values.
Loads and stores always get a pointer in Rn and usually a small post-index offset in Rm. One case
in four has Rn or Rm forced equal to Rd (aliasing). Memory: two 4 KiB pages at 0x7e0000000, the first
rw, the second rw / ro / PROT_NONE / unmapped; 512 random bytes straddle the page boundary, where
the pointers point, so accesses cross the boundary and permission faults are exercised.

## Verdicts

- `match`: both executed, every compared register and byte equal.
- `both_fault`: both faulted (the report counts the pairs of reasons: v2's Exception text and the
  emulator's signal).
- `lean_faults`: v2 ends with an `Exception` and the emulator executes. Acceptable only as
  documented fail-closed behaviour (v1's unmodelled vector FP, BF16, FP16 scalar arithmetic, ...);
  every such mnemonic is listed with its message.
- `emu_faults`: v2 executes and the emulator faults. Always a bug (v2 runs something that would
  trap), reduced and reported.
- `mismatch`: both executed, some register or byte differs. Reduced to a minimal reproducer:
  every X/V register, NZCV, FPSR, the memory window and the page permissions are zeroed or reset
  one at a time while the mismatch persists.

qemu is the reference; Unicorn is a second opinion (it is QEMU 5 and lacks some newer features:
for example it raises an exception on BFCVTN, and executes an `LD1R` that qemu correctly faults).
Their disagreements are listed at the end of each report.

## Base-ISA cases (`--space base*`)

`base-dpimm`, `base-dpreg`, `base-branch`, `base-pcrel`, `base-ldst`, `base-fp`, `base-sys`, or `base`
(all): each samples the encoding classes of `BASE_SPACES` alike (plus small subspaces that matter:
the system registers v1 executes, hints, barriers, exclusives, LSE, RCpc, DC ZVA), keeps the words
v1 decodes minus `base_excluded` (SVC, MSR SVCR, the AdvSIMD structure loads/stores), and draws
round-robin over instruction forms (llvm-mc mnemonic and operand shapes, SP/ZR operands and
condition codes kept; system registers other than the ones in `SYSREG_KEEP` collapsed). On top of the
SIMD runs' state: X edge values (0, 1, -1, INT_MIN/MAX of both widths, values near the shift widths
31-33, 63-65, 127-128, ...), tagged pointers into the window (5%), base registers of loads/stores
aligned to 16 or 8 most of the time, a random TPIDR_EL0 in half the cases, optionally a misaligned SP
(`--sp-misalign P`). PC-dependent words get a PC of their own: branches and BR/BLR/RET (40%) and
ADR/ADRP (60%) anywhere in user space (page starts and ends, 4 GiB and 1 MiB boundaries); branch
offsets random, small (landing on the code page), 0 (a branch to itself) or +4; register targets in
the code page, the PC itself, misaligned, tagged (top byte set), in the (non-executable) data window,
0 or random; literal loads get an offset and PC that put the literal in the data window (85%),
across into the second page, or elsewhere. `--pac off` runs qemu with `pauth=off`.

## Limits

- One instruction per case (branches included: the landing PC is reported, nothing runs there).
- Lean scans both pages of the memory window, as the emulators do (it scanned only 0x300 bytes
  around the window before 2026-12-01; the SIMD reports predate that).
- SP alignment checking (SCTLR_EL1.SA0, which Linux sets) is not emulated by qemu-user; SP is kept
  16-byte aligned.
- Neither emulator models FPCR != 0; v2 pins FPCR to 0 anyway.
- Unicorn aborts the process on some unallocated words (e.g. 0x7ef9f820); use `--backends qemu`
  for runs over raw encoding spaces that are not filtered by a decoder.
