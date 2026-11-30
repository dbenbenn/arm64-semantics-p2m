# Design: v2 of the Arm64 semantics (agreed 2026-11-30)

Status: design agreed, nothing built yet. Decode coverage that motivates it: `coverage/REPORT.md`.

## Goals

1. **More instructions.** v2 adds four groups that `Arm64.decode` rejects today. None of them needs new
   architectural state:
   - AdvSIMD scalar (`shl`/`ushr`/`sshr`/`add`/`neg`/`ushl`/`cmge`/`cmeq` on `d` registers, `ucvtf`, `scvtf`,
     `fcvtzs`, `fcvtzu`, `fabd`). This group includes `shl d8, d8, #56`, the only gap in OpenSSL's older
     AES-GCM kernels;
   - AdvSIMD by element (`umlal`, `umull`, `umlsl2`, `fmla`, `fmul`, `fmls` with `v.s[i]`);
   - AdvSIMD single-lane structure load/store (`ld4`/`st4 {...}[i]`);
   - SM3/SM4.

   SVE/SME (new Z/P state, and the vector length is a CPU parameter), MTE (tag memory), GCS and MOPS are
   left to v3 or later.
2. **CPU feature gating.** In v1 every instruction that decodes also executes, so the model is a CPU with
   every feature. In v2 the CPU is a parameter.

## Why v2 can be built on top of v1

- v1 halts on a word it does not decode (`Step.halt_unmapped`). Every judgment treats `.Halted` as
  failure: `subroutine_ok`/`reaches_outcome` need a return, panic, exit or OOM, and `safe_until`
  rejects `.Halted`. `Step` is deterministic. So a proved v1 judgment follows a run that only decodes v1
  words. An ISA that keeps v1's meaning on those words gives the same run, and the judgment still
  holds. This is proved once as a theorem; it adds nothing to the trusted base.
- Only `ISA_Semantics` (fetch, `Step`, `Steps`, `StepsUntil`) and the `Step`-dependent part of
  `Spec_Hoare`/`Spec_Placed` (about ten definitions: `reaches_stop`, `safe_until`, `safe_reaches`,
  `reaches_outcome`, `subroutine_ok`, `safe_subroutine_ok`, `exit_ok`, the `PlacedLib`/`MultiPlacedLib`
  `subroutineOk` forms) mention `Step`. Everything else is reused unchanged: `State`, memory, separation
  logic, `PlacedLib`, `Placement`, `Spec`, `HookOk`/`HookSat`, the libc contracts, `LinkOk`,
  `UserSpace.within`, and the missions' own SepProps.
- Published bundles cannot be edited and `Instr` cannot be extended, so v2 adds new bundles. Existing
  missions stay on v1.

## Shape

- **An ISA extension is a parameter.** It is a record with its own syntax type, decoder and evaluator.
  The evaluator reuses v1's helper functions, such as the vector shifts.
  The v2 `Step`/Hoare layer is generic in it: decode = v1's decoder, then the extension's. v3 is a
  new extension value. One theorem says a larger extension (agreeing on every word the smaller one
  decodes) preserves every judgment. That gives v1 → v2 and v2 → v3 transfer for free.
- **Features.** `Step` takes `cpu : Features` (FEAT_AES, FEAT_PMULL, FEAT_SHA3 for
  `eor3`/`bcax`/`rax1`/`xar`, FEAT_SHA256, FEAT_SHA512, FEAT_SM3, FEAT_SM4, FEAT_CRC32, FEAT_LSE, ...).
  - Every instruction, v1's included, is tagged with the feature it needs. Without it, the
    instruction is UNDEFINED and the run ends in `.Exception "SIGILL"`.
  - `MIDR_EL1` and the ID registers read back `cpu`'s values, the way Linux emulates them when it
    reports `HWCAP_CPUID`.
  - The process loader's `AT_HWCAP`/`AT_HWCAP2` are computed from `cpu`.
  - **Lifting proofs between CPUs.** Proved (`V2Proofs/Transfer.lean`): a v1 `subroutine_ok` holds
    in v2 for every extension on a CPU reporting every bit (`subroutine_ok_of_v1_full`), and a v2
    `subroutine_ok` stays true for a larger extension or a CPU reporting more bits with the same
    `MIDR_EL1` (`subroutine_ok_mono`). The other direction, from a full-feature proof down to a
    weaker CPU, does not follow from the statement alone. It depends on which instructions the run
    executes, and the statement does not say that. A proof for a weaker CPU therefore steps through
    the code with v2's step rule, whose only extra side condition per instruction (its capability
    bits are reported) is closed by `decide` from the hypotheses on `cpu`. Mission B's kernel proofs
    are re-run that way, not lifted.
- **Trust.** The new decode and evaluation cases are trusted. Before publication, test them
  instruction by instruction against Unicorn or qemu-aarch64 user mode, the way upstream tests v1
  against Sail and Unicorn. Upstream (google-deepmind/code-verification) is still at `8c8d371f`.
  Offering the cases upstream is dbenbenn's decision.

## AES-GCM on v2 (decided 2026-11-30)

dbenbenn chose to cover every CPU: a new mission (working name "AES-GCM every CPU", repo to be created) proving
that Debian OpenSSL's AES-GCM provider computes GCM-AE/GCM-AD whichever implementation the dispatcher picks.
It also verifies the start-up code that sets `OPENSSL_armcap_P` from `getauxval` and `MIDR_EL1`
(`OPENSSL_cpuid_setup`, `_armv8_cpuid_probe`). The one remaining hypothesis is that the `OPENSSL_armcap` environment
variable is unset, or claims only features the CPU has.
