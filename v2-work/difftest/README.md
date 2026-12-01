# Differential testing of semantics v2

One instruction, three executions: v2 in Lean (`Arm64.V2.decode E` then
`Arm64.V2.execDecoded cpu {} d s`), qemu-user 10.2.4 (`qemu-aarch64 -cpu max`) and Unicorn 2.1.4
(`UC_CPU_ARM64_MAX`, a QEMU 5 base). Every architectural register is compared after the step:
X0-X30, SP, PC, NZCV, V0-V31, FPSR (the bits v1 models, `fpsrMask` = 0x0800009f), and every
changed byte of a two-page memory region. FPCR is 0 on all three sides.

## Pieces

| file | what |
|---|---|
| `../../V2Tests/DiffStep.lean` | Lean executable `diffstep` (lake target in `lakefile.toml`). Reads cases on stdin, prints the state after one v2 step. `diffstep <ext>` with `<ext>` one of `empty`, `simdScalar`, `simdElem`, `simdLane`, `cryptoSm`, `isa`; `--hwcap H H2` runs on that CPU instead of `Cpu.full 0`; `--decode` reads hex words and prints `b` (v1 decodes), `1` (v1 rejects, the extension decodes) or `0`. A new extension is one `import` plus one row of `exts`. |
| `qemu/runner.c`, `qemu/tramp.S`, `qemu/build.sh` | Static aarch64-linux-musl program (built with zig) run under `qemu-aarch64`. A two-page trampoline at 0x300000000 loads the whole state, executes the word at 0x300000800, stores the whole state back (TPIDR_EL0 is the one scratch register), and a SIGILL/SIGSEGV/SIGBUS/SIGFPE/SIGTRAP handler on an alternate stack resumes at a recovery stub. `runner --hwcap` prints `AT_HWCAP AT_HWCAP2`. |
| `difftest.py` | Case generator, the three backends, the comparison, minimal-reproducer reduction, report. |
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

## Against Arm's specification

`../sailcheck` adds a third oracle, Sail-ARM (Arm's ASL, Armv9.4) executed by Isla, as a `sail` backend
of a copy of this harness; see its RESULTS.md and `tools/setup.sh`.

## On a real device

`--backends device` runs the same static runner natively on an AArch64 Linux or Android device over
adb (`adb push` to `/data/local/tmp`, then `adb shell -T`). v2 is gated with the device's own
`AT_HWCAP`/`AT_HWCAP2` (read by `runner --hwcap` on the device), so SIGILLs are compared too.
`ADB_SERIAL` picks the device and `ADB` overrides the adb binary.

```
ADB_SERIAL=100.x.y.z:PORT python3 difftest.py run --ext isa --space simd -n 20000 --backends device --out results/device-isa.txt
```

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

## Limits

- One instruction from a fixed PC (0x300000800); branches and PC-relative forms are not the target.
- Lean scans memory only from 0x300 bytes before the window to 0x300 after it; the emulators scan
  both pages, so a stray store elsewhere shows up as a mismatch, never as a silent agreement.
- SP alignment checking (SCTLR_EL1.SA0, which Linux sets) is not emulated by qemu-user; SP is kept
  16-byte aligned.
- Neither emulator models FPCR != 0; v2 pins FPCR to 0 anyway.
- Unicorn aborts the process on some unallocated words (e.g. 0x7ef9f820); use `--backends qemu`
  for runs over raw encoding spaces that are not filtered by a decoder.
