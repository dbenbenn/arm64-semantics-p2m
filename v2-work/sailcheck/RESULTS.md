# Semantics v2 against Sail-ARM (Arm's ASL) — results (2026-12-01)

Lean `diffstep` (v2, this repository at the published `Def_Arm64V2_*` bundles)
against **Sail-ARM Armv9.4** (the REMS group's mechanical translation of Arm's 2023 ASL,
`arm-v9.4-a` of rems-project/sail-arm, Isla snapshot `armv9p4.ir.gz` of 2024-12-09) executed
concretely by **Isla** (rems-project/isla e9b5d94, patched, below), with qemu-user 10.2.4
(`-cpu max`) as the third side. Same harness as v2-work/difftest (a copy in `difftest/`, with a
`sail` backend added): same case generator, comparison, reducer and report format.
Reports: `difftest/results/*.txt`, counts `*.json`, stderr `*.log`.

**Summary: v2, Sail-ARM and qemu agree on every case of every v2 group run: 0 value
mismatches, 0 "v2 executes, Sail faults", 0 "Sail executes, v2 faults"** — four groups, the
combined `isa`, the eight targeted FP/crypto runs (FP special values), the full SM4 S-box
sweep, and the LD/ST lane forms including faulting accesses (page permissions modelled). So
no shared misreading of the ASL between v2 and qemu shows up on these samples. The only Sail
vs qemu differences are in the v1 sample, on v1 vector-FP forms v2 does not model (v2 faults
closed there), and both are limits of the Isla harness, not of Sail-ARM (section 4).

Columns: cases; instruction forms drawn (llvm-mc mnemonic + operand shapes); mnemonics;
then match / both fault / v2 faults & other executes / other faults & v2 executes / value mismatch.

| run | cases | forms | mnemonics | v2 vs Sail: match / both fault / v2 faults / Sail faults / mismatch | v2 vs qemu (same columns) | Sail vs qemu |
|---|---|---|---|---|---|---|
| cryptoSm | 20000 | 9 | 9 | 20000 / 0 / 0 / 0 / **0** | 20000 / 0 / 0 / 0 / **0** | match 20000, both fault 0, fault differs 0, mismatch 0 |
| focus-elem-fp | 10000 | 32 | 4 | 10000 / 0 / 0 / 0 / **0** | 10000 / 0 / 0 / 0 / **0** | match 10000, both fault 0, fault differs 0, mismatch 0 |
| focus-fcvtxn-fabd-fmulx | 10000 | 21 | 7 | 10000 / 0 / 0 / 0 / **0** | 10000 / 0 / 0 / 0 / **0** | match 10000, both fault 0, fault differs 0, mismatch 0 |
| focus-frecpe-frsqrte | 10000 | 6 | 3 | 10000 / 0 / 0 / 0 / **0** | 10000 / 0 / 0 / 0 / **0** | match 10000, both fault 0, fault differs 0, mismatch 0 |
| focus-frecps-frsqrts | 10000 | 4 | 2 | 10000 / 0 / 0 / 0 / **0** | 10000 / 0 / 0 / 0 / **0** | match 10000, both fault 0, fault differs 0, mismatch 0 |
| focus-scalar-fp-all | 10000 | 204 | 86 | 10000 / 0 / 0 / 0 / **0** | 10000 / 0 / 0 / 0 / **0** | match 10000, both fault 0, fault differs 0, mismatch 0 |
| focus-sm3 | 10000 | 7 | 7 | 10000 / 0 / 0 / 0 / **0** | 10000 / 0 / 0 / 0 / **0** | match 10000, both fault 0, fault differs 0, mismatch 0 |
| focus-sm4 | 10000 | 2 | 2 | 10000 / 0 / 0 / 0 / **0** | 10000 / 0 / 0 / 0 / **0** | match 10000, both fault 0, fault differs 0, mismatch 0 |
| focus-sqrdml | 10000 | 24 | 4 | 10000 / 0 / 0 / 0 / **0** | 10000 / 0 / 0 / 0 / **0** | match 10000, both fault 0, fault differs 0, mismatch 0 |
| isa | 8000 | 483 | 129 | 7340 / 660 / 0 / 0 / **0** | 7340 / 660 / 0 / 0 / **0** | match 7340, both fault 660, fault differs 0, mismatch 0 |
| simdElem | 20000 | 114 | 31 | 20000 / 0 / 0 / 0 / **0** | 20000 / 0 / 0 / 0 / **0** | match 20000, both fault 0, fault differs 0, mismatch 0 |
| simdLane | 4000 | 202 | 9 | 3066 / 934 / 0 / 0 / **0** | 3066 / 934 / 0 / 0 / **0** | match 3066, both fault 934, fault differs 0, mismatch 0 |
| simdLane-2 | 4000 | 199 | 9 | 3098 / 902 / 0 / 0 / **0** | 3098 / 902 / 0 / 0 / **0** | match 3098, both fault 902, fault differs 0, mismatch 0 |
| simdScalar | 20000 | 204 | 86 | 20000 / 0 / 0 / 0 / **0** | 20000 / 0 / 0 / 0 / **0** | match 20000, both fault 0, fault differs 0, mismatch 0 |
| v1-validation | 10000 | - | 207 | 6587 / 2802 / 611 / 0 / **0** | 6587 / 2771 / 642 / 0 / **0** | match 7192, both fault 2771, fault differs 31, mismatch 6 |

SM4E S-box sweep (`sm4_sbox.py`: round 0 through all 256 S-box entries at all 4 byte positions,
with and without Rd = Rn, 1,024 cases): v2 = Sail = qemu on all 1,024.

Clamp counter (integers beyond ±2^126 represented mod 2^125, section 1): simdScalar 506 cases,
focus-fcvtxn-fabd-fmulx 492, focus-scalar-fp-all 214, isa 67, v1 68 — register shifts with large
shift counts and FCVTZS/FCVTZU of huge values (RoundDown before saturation); all of them in the
v2 groups matched v2 and qemu.

## 1. The oracle

`runner/` (`sailstep`, Rust, against isla-lib): loads the IR once, then per input line (the
difftest case format) runs `isla_footprint(opcode)` from a fully concrete state and prints the
final X0-X30, SP, NZCV, FPSR, V0-V31 and changed memory bytes in the format the Lean and qemu
runners use. 20 worker threads; ~60 register-only cases/s, ~4-7 memory cases/s (stage-1
table walks are interpreted).

Machine state: AArch64 EL0 (SP_EL0), every PSTATE field concrete (DAIF masked, NZCV from the
case); CPACR_EL1.FPEN = 11, FPCR = 0, SVE off at EL0 (ZEN = 0); all features of the snapshot on
plus FEAT_SM3/SM4/SHA3/SHA512 and v8.2-v9.4 (`isla-cfg/armv9p4.toml`); stage-1 MMU on with
identity-mapped 4 KiB pages of Normal write-back memory, built per case: page 0 EL0 RW,
page 1 RW / RO / invalid (the harness's `w r n u`; PROT_NONE and unmapped are both an invalid
descriptor here); the controls of features that would otherwise be UNKNOWN after reset
(TCR2, SCTLR2, PIR/PIRE0, POR, MAIR2, HCRX, GCSCR, ZCR, SMCR) are 0. Exceptions are taken by the
model to EL1 and reported as `exc:EC:ISS` from ESR_EL1 (data aborts are EC 0x24 with DFSC
translation/permission fault level 3, UNDEFINED is EC 0x00).

Changes needed to make Isla run Sail-ARM's AdvSIMD/FP concretely (all in this repo):

1. `tools/patch_ir.py`: V registers. Sail keeps them in `_Z : vector(32, bits(2048))`; Isla's
   concrete bitvectors stop at 129 bits, so every V value became an SMT term. V_read/V_set
   are redirected to a new `isla_V : vector(32, bits(128))` — exact for AArch64 AdvSIMD with
   SVE disabled (both branches of the original V_set write ZeroExtend(value,128) to bits
   127:0; only Z bits above 127 differ).
2. `tools/patch_ir.py`: entry point. `isla_footprint` calls `__DecodeA64` in a catch-all, so an
   ASL `SEE` (Sail throws Error_See to make the top level retry the decode) ended as UNDEFINED
   (found on FMOV Vd.4H, #imm: the FCVTZS fixed-point clause matches first and SEEs to asimdimm).
   It now calls the model's own top level `__DecodeExecute` (fetch.sail: SEE retry, UNDEFINED
   taken as the architectural exception). All runs here use the patched entry point (the
   earlier runs, kept in `difftest/results-pre-see/`, gave the same agreement).
3. `patches/real.rs` + `patches/isla-real-bigint.patch` (isla-lib): Sail-ARM's FP uses ASL
   `real` arithmetic (FPUnpack, FPRound, FPToFixed, ...), which upstream Isla leaves
   unimplemented. Added exact rational arithmetic (num-rational) for the concrete case; reals
   are carried as canonical `p/q` strings. Square root is exact when the radicand is a square,
   otherwise floor at 2^-2400 plus half a unit (never on a rounding boundary).
4. Same patch: Isla's integers are i128 and wrap. ASL computes e.g. `element << shift` with
   shift up to 127 before SatQ (SQSHL/UQRSHL register forms). Integer add/sub/mul/neg/shl/shr/
   pow2/RoundDown/RoundUp are now exact, and a result beyond ±2^126 is represented by a value
   with the same sign, magnitude ≥ 2^125 and equal modulo 2^125, so every comparison with a
   bound below 2^125 and every bit below 125 is right; each use is counted and reported
   (`clamp=N` on the output line, totals in each report). Before this fix the oracle reported
   3 false mismatches in 400 SQSHL/UQRSHL cases.

Self-checks (`difftest/results/selfcheck-*.txt`, `difftest/selfcheck_fp.py`):
- (a) one bit of V0 flipped on the Sail input only: every case reported as a `v0` mismatch;
  FPSR.IXC flipped likewise reported as `fpsr`.
- (b) v1 instructions ADD (vector), EOR3, AESE, PMULL, PMULL2 agree with v2 and qemu; the v1
  sample below (10,000 cases, 207 mnemonics) agrees everywhere v2 executes.
- (c) ten FP results derived by hand from the architecture, independent of any emulator, all
  as expected: FRECPE(1.0f) = 0x3f7f8000; FRSQRTE(4.0f) = 0x3eff8000; FRECPE(+0) = +inf with
  DZC; FABD(1,3) = 2; FADD 1 + 2^-24 = 1 with IXC; FCVTXN(1+2^-52) = 0x3f800001 (round to odd)
  with IXC; FMULX(0, inf) = 2.0 with no IOC; FRECPX(1.5) = 2.0; FRECPS(2,1) = 0;
  FRSQRTS(2,1) = 0.5.

## 2. Runs

Same sampling as v2-work/difftest: `--space simd` samples the AdvSIMD/FP/crypto/ld-st spaces,
keeps the words the group decodes and v1 rejects, and draws round-robin over instruction forms
(llvm-mc mnemonic + operand shapes); `--vmode fp` fills V registers with one FP lane width and
mostly special values; one case in four aliases Rn or Rm with Rd; memory window straddles a
page boundary with the second page rw/ro/none/unmapped.

- v1-validation: `--spec v1 --base-only`, 10,000 cases (v1 classes; 207 mnemonics).
- simdScalar, simdElem, cryptoSm: 20,000 each, every form the group decodes (204 / 114 / 9).
- simdLane: two runs of 4,000 (seeds 24, 41): 202 and 199 forms, 219 distinct together (the
  20,000-case qemu run drew 230; the remaining forms are rarer operand shapes of the same
  mnemonics); ~23% of cases fault (crossing into a ro/invalid page) and fault on all three.
- isa (all four groups combined): 8,000 cases, 483 forms.
- Targeted (`--vmode fp` where FP), 10,000 each: FRECPE/FRSQRTE/FRECPX; FRECPS/FRSQRTS;
  FCVTXN/FABD/FMULX/FCVTZS/FCVTZU/SCVTF/UCVTF; all simdScalar on FP lanes; by-element
  FMUL/FMULX/FMLA/FMLS (h, s, d; 32 forms); SM4E/SM4EKEY; SM3*; SQRDMLAH/SQRDMLSH/SQRDMULH/
  SQDMULH by element.

## 3. Disagreements

**None involving v2.** Every value, FPSR bit and memory byte agrees on every case where the
three execute, and the three fault on the same cases (v2 `permission_fault`, Sail EC 0x24,
qemu SIGSEGV for LD2-4/LD2R-4R/ST2-4 crossing into a ro/invalid page; for the v1 classes also
UNDEFINED encodings).

## 4. Sail vs qemu on the v1 sample (outside v2; harness limits, not spec findings)

v2 fails closed on all of these (v1's unmodelled vector FP), so they say nothing about v2:
- FADDP/FMAXP/FMINP/FMAXNMP/FMINNMP **vector, Q=1** (31 cases): `err` — the pairwise
  operand `operand2:operand1` is 256 bits, beyond Isla's concrete width, so it becomes
  symbolic and the real-number primitives refuse it. (The scalar pairwise forms in simdScalar
  read 128 bits and run.)
- FRINTA/I/N/Z vector on values ≥ 2^126 (6 cases): Sail computes `RoundDown(value)` as an ASL
  integer, which here exceeds Isla's i128; flagged by the clamp counter. Not an error in
  Sail-ARM.

## 5. 2026-09 ASL vs Sail-ARM v9.4 for the instructions tested

Line-by-line comparison (decode, execute and the shared functions below them) of every v2
mnemonic, all AdvSIMD forms, between sail-arm `arm-v9.4-a` (111345b) and Arm's
ISA_A64_xml_A_profile-2026-09 (`tools/asl.py` prints the 2026-09 ASL; `asl-compare/` has
side-by-side helpers). **No difference reachable in our context (EL0, FPCR = 0, no SVE/SME
streaming).** Differences found, all unreachable here:
- FCVT{A,M,N,P,Z}{S,U} / SCVTF / UCVTF integer forms: 2026-09 uses AArch64_CheckFPEnabled for
  the scalar form when FEAT_FPRCVT (differs only by the SME streaming-mode trap).
- FPProcessException: the IMPDEF trapping question is renamed and inverted (only with FPCR
  trap enables set).
- FRECPE/FRSQRTE single precision: new integer formulations of the FEAT_RPRES estimates (only
  with FPCR.AH = 1; the RecipEstimate one is equal anyway, the RSqrt one not compared).
- LD2-4/ST2-4/LDnR: AddressIncrement/AddressAdd (FEAT_CPA2 checks), accdesc fields, LSE2
  atomicity split by AllInSCAGranule, no SPE sampling call — no effect on values or faults.
- Decode-time UNDEFINED checks for unallocated sizes (ABS/ADD/CMEQ/CMTST scalar size != 11,
  shift-by-immediate immh = 0000, FCVTXN sz = 0) moved from the decode body into the encoding
  tables — the encodings stay unallocated.
- Register shifts (SSHL ... UQRSHL): ShiftSat clamps the shift to ±(esize+1) — same results
  and QC for every shift.
Checked equivalent: FRECPE/FRSQRTE (8-bit tables, zero/inf/NaN/denormal/overflow threshold),
FRECPS/FRSQRTS (op1 negated, inf×0 → +2.0/+1.5), FRECPX, FCVTXN round-to-odd, FABD (FPAbs
clears a NaN's sign at AH=0), FMULX (inf×0 → ±2.0), FMLS (negates the Vn element, not the
product), fp16 by-element (index H:L:M, Rm in V0-V15), per-lane FPSR accumulation,
SQRDMLAH/SQRDMLSH (accumulate before rounding, one SignedSatQ), SQDMULH/SQRDMULH, SM3*/SM4*
(S-box compared entry by entry), LDn/STn single and LDnR layouts (register wrap mod 32,
post-index by selem*ebytes or Xm), saturating shifts and QC.
Not compared: the old decoder's clause order/SEE priority against the 2026-09 encoding tables
(spot checks only; the runs exercise it), ROR/ROL (ASL library, not in the release), the
memory path below Mem (translation, watchpoints), the RPRES square-root estimate.

## 6. What is not covered

- Feature gating (SIGILL per HWCAP): out of scope; Sail runs with every feature on.
- FPCR ≠ 0 (FZ, DN, rounding modes, AH): neither qemu-user nor v2 model it; Sail could, but
  there is nothing to compare against.
- Memory: alignment checking off (SCTLR_EL1.A = 0, as Linux); PROT_NONE and unmapped are the
  same invalid descriptor; partial stores before a fault are not compared (faults are compared
  as faults). Fault kinds differ in wording only (v2 says permission_fault, Sail reports
  translation fault for invalid pages) — not compared.
- One instruction from a fixed PC; no branches or PC-relative forms.
- SQRDMLAH/SQRDMLSH (three-same) and SDOT/UDOT (vector) are not decoded by v2 (as in the qemu
  results), so they are not in the group runs.
- v1 vector pairwise FP with Q=1 and FRINT* on huge values (section 4) cannot be checked with
  this harness.

## 7. Since 2026-12-01: one harness, and v1's base instruction set

The harness copy in `difftest/` was merged into `../difftest/difftest.py`; `difftest/difftest.py` is
now a shim that loads it, so the commands below still work. Check: `focus-sm4` rerun with the merged
harness (seed 36, 10,000 cases) gives the same per-mnemonic counts on Sail and qemu as the report
above. The oracle changed with the merge, for the base-ISA runs (none of it affects the instructions
above): `sailstep` reports the PC after the step (`_PC` when `__BranchTaken`, else PC + 4) and
TPIDR_EL0; SCTLR_EL1 gets Linux's SA0, DZE, UCT, nTWE and nTWI, TCR_EL1 Linux's TBI0, DCZID_EL0 = 4;
store-exclusives pass (`__exclusive_always_succeeds`); `tools/patch_ir.py` records ASL
`EndOfInstruction()` so that hints of unimplemented features (PSB CSYNC, ...) complete as NOPs instead
of being reported as exceptions. The base-ISA runs against Sail (`difftest/runbase.sh`, reports
`difftest/results/base-*.txt`) are written up in `../difftest/RESULTS-base.md`.

## How to rerun

```
tools/setup.sh                       # clone isla + snapshot + sail-arm into dl/, patch, build runner
cd difftest
python3 selfcheck_fp.py              # (c)
SAIL_PERTURB=v0 python3 difftest.py run --spec 4e208420,4e284820 -n 20 --backends sail,qemu   # (a)
N=20000 N_V1=10000 N_LANE=4000 N_FOCUS=10000 ./runall.sh   # every run above (~1.5 h, 20 threads)
python3 sm4_sbox.py                  # SM4E S-box sweep (also in runall.sh)
python3 cmp2.py WORD...              # Sail vs qemu only, with reduction
python3 mktables.py                  # the tables above
```
Lean side needs `lake build diffstep` in arm64-semantics-p2m and the qemu runner there
(read-only use). `SAIL_THREADS` sets the oracle's worker threads (default 20).
