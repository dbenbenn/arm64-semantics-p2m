# Differential test results (2026-11-30)

Lean `diffstep` (v2 at the group files of 2026-11-30 ~18:00 CET) against qemu-user 10.2.4
(`-cpu max`) and Unicorn 2.1.4 (`UC_CPU_ARM64_MAX`). Reports: `results/*.txt` (per-mnemonic
tables, fault reasons, examples), counts in `results/*.json`. How to rerun: README.md.

**Summary: no value mismatch and no "v2 executes, emulator faults" anywhere** (v1 classes, the four
groups, the combined `isa`, targeted runs, gating on four CPU models). Every case where v2 raises an
Exception and qemu executes is a documented fail-closed form, listed below.

## Harness self-checks

- A deliberately perturbed input (one bit of V0 flipped on the Lean side only) is reported as a
  `v0` mismatch; an FPSR change likewise.
- qemu and Unicorn agree with each other on every executed case; they differ only on faults
  (below), and qemu is the reference there.

## 1. v1 validation (ext `empty`): `results/v1-validation.txt`

40,000 cases, seed 2, `--spec v1 --base-only` (only words v1 decodes): AdvSIMD shift by immediate
and modified immediate, three-same, two-reg-misc, PMULL/PMULL2 (8- and 64-bit), AESE/AESD/AESMC/AESIMC,
EOR3/BCAX, LD1/ST1 single structure (no offset and post-index, incl. LD1R).

| vs | match | both fault | v2 faults, emulator executes | emulator faults, v2 executes | value mismatch |
|---|---|---|---|---|---|
| qemu | 26,260 | 11,117 | 2,623 | 0 | **0** |
| Unicorn | 26,260 | 11,127 | 2,613 | 0 | **0** |

No v1 bug found. 131 integer/crypto/load-store mnemonics matched (e.g. AES* ~1,000 cases each,
EOR3 and BCAX ~2,500 each, PMULL and PMULL2 ~2,500 each, LD1/ST1 ~4,700 executed, all the saturating shifts with FPSR.QC).

Both-fault pairs are consistent: v2 `permission_fault` with SIGSEGV (LD1/ST1/LD1R across into a
read-only, PROT_NONE or unmapped page), v2 "unsupported" with SIGILL (unallocated encodings inside the
classes v1 decodes broadly).

v2 faults where qemu executes (fail-closed, acceptable): all v1 vector FP (FADD, FABD, FCM*, FCVT*,
FRINT*, FRECPE, FSQRT, FMLAL, ..., "vector FP not modeled"); BFCVTN/BFCVTN2; ST2/ST3/ST4 single
structure post-index (v1's `st1SinglePost` branch takes the whole class and raises "unsupported",
so the v2 extension never sees these words, as the SimdLane author noted).

Cosmetic v1 findings (exception text only, behaviour is fail-closed and right):
- `simdThreeSame` u=1 size=1x opcode 26 is FABD but the message says "BFDOT" (e.g. 2eaad651).
- FMLAL (0e22ec20, u=0) is reported as "FMLAL2/FMLSL2".
- BFCVTN (0ea16852, FEAT_BF16) is reported as "architecturally UNDEFINED".

## 2. Feature gating: `results/gating.md` (ext `empty`), `results/gating-isa.md` (ext `isa`)

AT_HWCAP/AT_HWCAP2 read in the guest for every qemu 10.2.4 CPU model (13 models; full bit lists in
the files). For 44 representative words (AES, PMULL, SHA1, SHA2, CRC32, LSE, FP16, RDM, JSCVT, FCMA,
LRCPC, LRCPC2, SHA3, SM3, SM4, DotProd, SHA512, FHM, FlagM, SB, FRINT, I8MM, BF16, CSSC, and the v2
by-element and lane forms):

- **qemu raises SIGILL exactly when the model's HWCAP bit is clear, for every word and model.**
  cortex-a53/a57/a72/a35 (HWCAP 0x8fb: FP ASIMD AES PMULL SHA1 SHA2 CRC32 CPUID) SIGILL on
  LSE, FP16, RDM, DotProd, SHA3, SHA512, SM3, SM4, LRCPC, ...; cortex-a55/a76/neoverse-n1 add
  ATOMICS FPHP ASIMDHP RDM LRCPC DCPOP ASIMDDP; a710/n2/v1/max have SHA3 SM3 SM4 SHA512 ...; only
  `max` has CSSC.
- **v2 (on a `Cpu` with the model's bits) raises SIGILL exactly when qemu does**, for every word v2
  decodes: v1's `baseReqs` (CRC32, LSE, LRCPC, ILRCPC, SHA3, SHA512, AES, PMULL, SHA1/2) and the
  groups' `reqs` (SM3, SM4, ASIMDDP, ASIMDRDM, ASIMDHP). No disagreement.
- Whole-group version: `--cpu cortex-a53|cortex-a55|neoverse-n1` runs of 10,000 `isa` cases each
  with v2 gated by the model's HWCAPs (`results/isa-cpu-*.txt`): 0 disagreements; v2 SIGILLs on
  exactly the words qemu SIGILLs (a53: the FP16/RDM/DotProd by-element forms and SM3/SM4; a55 and
  n1: SM3/SM4).
- Words v2 decodes but always fails closed (Exception regardless of CPU): FMLAL, FJCVTZS, FADD H,
  FRINT32X (v1 classes).

## 3. The four groups and `isa`

`--space simd`: words sampled over the AdvSIMD vector/scalar, FP, crypto and SIMD load/store spaces,
kept when the group's decoder accepts them and v1 rejects them, then drawn round-robin over
instruction forms (mnemonic + operand shapes), so every form the decoder accepts is covered; one
case in four has Rn or Rm = Rd.

| ext | cases | forms | qemu: match / both fault / v2 faults / emu faults / mismatch | Unicorn |
|---|---|---|---|---|
| simdScalar | 20,000 | 204 | 20,000 / 0 / 0 / 0 / **0** | all match |
| simdElem | 20,000 | 114 | 20,000 / 0 / 0 / 0 / **0** | all match |
| simdLane | 20,000 | 230 | 15,408 / 4,592 / 0 / 0 / **0** | 39 "v2 faults": Unicorn quirk, below |
| cryptoSm | 80,000 | 9 | 80,000 / 0 / 0 / 0 / **0** | all match |
| isa (all four) | 40,000 | 551 | 37,756 / 2,244 / 0 / 0 / **0** | 18 Unicorn quirk |

simdLane's both-faults are all v2 `permission_fault` with qemu SIGSEGV (accesses crossing into a
ro/none/unmapped page), across LD2-4, LD2R-LD4R, ST2-4.

Targeted runs on the areas flagged as written from memory of the ASL (`runfocus.sh`, `--vmode fp`:
each case's V registers use one FP lane width, mostly ±0, ±inf, quiet/signalling NaNs, subnormals,
largest normal, values near 1.0):

| run | cases | result (qemu and Unicorn) |
|---|---|---|
| FRECPE, FRSQRTE, FRECPX (s, d) | 20,000 | all match |
| FRECPS, FRSQRTS | 6,151 | all match |
| FCVTXN, FABD, FMULX, FCVTZS/ZU, SCVTF/UCVTF | 20,000 | all match |
| all simdScalar, FP lanes | 20,000 | all match |
| by-element FMUL/FMULX/FMLA/FMLS (h, s, d; vector and scalar) | 20,000 | all match |
| SM4E, SM4EKEY | 20,000 | all match |
| SM3SS1, SM3TT1A/1B/2A/2B, SM3PARTW1/2 | 20,000 | all match |
| SM4E S-box sweep (`sm4_sbox.py`): round 0 driven through all 256 entries at all 4 byte positions, with and without Rd = Rn | 1,024 | all match |

FPSR is compared on every case (IOC, DZC, OFC, UFC, IXC, IDC, QC). The FP inputs do raise flags: in a
3,000-case FRECPE/FRSQRTE sample qemu set IOC in 436 cases, DZC in 206, OFC|IXC in 95; vector FP cases
of simdElem exercise the ORing of flags over lanes.
Register-list wrap V31 -> V0 in LD2-4/ST2-4 is covered by the random Rt (3 of 32 values for LD4).

### Decoder coverage gaps found (fail closed, not bugs)

Sampling the scalar spaces with `isa` (llvm-mc names), these FEAT_FP16 / RDM / DotProd forms are
**not decoded** by v2 (qemu `-cpu max` executes them):
- Scalar half-precision (H) three-same and two-reg-misc: FABD, FACGE, FACGT, FADDP (h), FCMEQ,
  FCMGE, FCMGT, FCMLE, FCMLT, FCVT{A,M,N,P}{S,U}, FCVTZS, FCVTZU, FMAXNMP, FMAXP, FMINNMP, FMINP,
  FMULX, FRECPE, FRECPS, FRECPX, FRSQRTE, FRSQRTS, SCVTF, UCVTF (only the by-element H forms are in).
- SQRDMLAH/SQRDMLSH (three-same extra, vector and scalar; the by-element forms are decoded) and
  SDOT/UDOT vector (non-element).
- ST2/ST3/ST4 single post-index (v1 takes the class, see section 1).

## Real hardware: Google Pixel 11 (2026-12-01): `results/device-*.txt`

The same runner, run natively on a Pixel 11 (Android 17, Linux 6.12.69, CPU part 0xd8b) over adb
(`rundevice.sh`, `--backends device`), with v2 gated by the phone's own `AT_HWCAP`/`AT_HWCAP2`. The phone
reports every extension the four groups use (SM3, SM4, FP16, RDM, DotProd, SHA3, SHA512, ...), so no
instruction is gated off. No emulator is involved: the reference is the silicon.

| run | cases | match | both fault | v2 faults, device executes | device faults, v2 executes | mismatch |
|---|---|---|---|---|---|---|
| simdScalar | 20,000 | 20,000 | 0 | 0 | 0 | **0** |
| simdElem | 20,000 | 20,000 | 0 | 0 | 0 | **0** |
| simdLane | 20,000 | 15,409 | 4,591 | 0 | 0 | **0** |
| cryptoSm | 20,000 | 20,000 | 0 | 0 | 0 | **0** |
| isa (all four) | 20,000 | 18,235 | 1,765 | 0 | 0 | **0** |
| v1 classes (`--spec v1 --base-only`) | 20,000 | 13,084 | 5,582 | 1,334 | 0 | **0** |
| focus FRECPE/FRSQRTE/FRECPX (FP specials) | 20,000 | 20,000 | 0 | 0 | 0 | **0** |
| focus FRECPS/FRSQRTS | 20,000 | 20,000 | 0 | 0 | 0 | **0** |
| focus FCVTXN/FABD/FMULX/FCVTZ*/[SU]CVTF | 20,000 | 20,000 | 0 | 0 | 0 | **0** |
| focus all simdScalar, FP lanes | 20,000 | 20,000 | 0 | 0 | 0 | **0** |
| focus by-element FMUL/FMULX/FMLA/FMLS | 20,000 | 20,000 | 0 | 0 | 0 | **0** |
| focus SM4E/SM4EKEY | 20,000 | 20,000 | 0 | 0 | 0 | **0** |
| focus SM3* | 20,000 | 20,000 | 0 | 0 | 0 | **0** |

Both-faults: v2 `permission_fault` with SIGSEGV (accesses crossing into a ro/none/unmapped page), v2
"unsupported" with SIGILL (unallocated encodings), and FAMIN/FSCALE, which v2 gates off and the phone
lacks. The 1,334 "v2 faults, device executes" are all documented fail-closed forms: v1's vector FP
arithmetic, BFCVTN/BFCVTN2, FMLAL/FMLSL, and ST3 single post-index (v1's `st1SinglePost`).

## Real hardware, one core type at a time (2026-12-01/02): `results/pixel11-*`, `results/pixel4-*`, `results/pi400-*`

The same 13 runs (260,000 cases) on each core type of two phones, pinned with `taskset` and with v2
gated by that core's `AT_HWCAP`s and run with its `MIDR_EL1` (`rundevice-pixel11.sh`,
`rundevice-pixel4.sh`; devices described in RESULTS-base.md section 6):

| core | match | both fault | v2 faults, device executes | device faults, v2 executes | mismatch |
|---|---|---|---|---|---|
| Pixel 11, Arm 0xd8b | 246,728 | 11,938 | 1,334 | 0 | **0** |
| Pixel 11, Arm 0xd8c | 246,728 | 11,938 | 1,334 | 0 | **0** |
| Pixel 4, Kryo 485 Silver (0x805) | 183,886 | 74,886 | 1,228 | 0 | **0** |
| Pixel 4, Kryo 485 Gold (0x804) | 183,886 | 74,886 | 1,228 | 0 | **0** |
| Raspberry Pi 400, Cortex-A72 (0xd08) | 166,687 | 92,103 | 1,210 | 0 | **0** |

The Pixel 4 has no SM3 or SM4: its 60,000 SM3/SM4 cases per core type SIGILL on the device and in v2
alike, which compares the feature gating on silicon from the other side. The Pi 400 has no
cryptography extension, FP16, RDM or DotProd at all: those forms SIGILL on the Pi and in v2 alike. The "v2 faults" cases are the
documented fail-closed forms of v1 (vector FP, BFCVTN, FMLAL, ST3 single post-index).

## Emulator notes

- Unicorn executes some loads that cross into the PROT_NONE/unmapped second page (LD1R, LD2-LD4,
  LD2R-LD4R; e.g. 4d40cc60 `ld1r {v0.2d}, [x3]` with qemu faulting at the page boundary
0x7e0001000), where qemu and v2 fault: a Unicorn
  bug; these show as Unicorn "v2 faults" rows.
- Unicorn aborts the whole process (SIGABRT) on 0x7ef9f820 (unallocated): runs over raw spaces
  should use `--backends qemu`; the group runs only feed decoded words, so they are not affected.
- Unicorn raises an exception on BFCVTN/BFCVTN2 (no FEAT_BF16 in its QEMU 5 base) and executes the
  unallocated 2f06fca7 / 6f06fd51, where qemu raises SIGILL.
