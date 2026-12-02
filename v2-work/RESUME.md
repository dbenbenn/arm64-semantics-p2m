# Semantics v2: state (2026-11-30)

Plan: ../DESIGN-v2.md. Decisions (dbenbenn 2026-11-30): four instruction groups (AdvSIMD scalar, by-element,
single-lane ld/st, SM3/SM4), CPU feature gating as designed, and an AES-GCM "every CPU" mission (all dispatch
paths + OPENSSL_cpuid_setup) on v2.

Done (commit 1cbce57):
- `Definitions/Def_Arm64V2_Cpu.lean` (Cpu = hwcap/hwcap2/midr, Linux 6.12 bit names), `_Ext` (Ext interface,
  append, Extends), `_BaseReqs` (FIRST CUT, being audited), `_Semantics` (decode, gating, MIDR emulation, Step),
  `_Hoare` (judgments over V2.Step).
- `V2Proofs/Transfer.lean`: subroutine_ok_of_v1(_full), subroutine_ok_mono (extension and CPU), extends lemmas.
  Axioms: propext, Classical.choice, Quot.sound.

In progress (background agents, started 2026-11-30 ~17:10 CET; brief in BRIEF.md):
- groups: Def_Arm64V2_SimdScalar, _SimdElem, _SimdLane, _CryptoSm (+ V2Tests/<Group>.lean)
- differential test harness vs Unicorn 2.1.4 / qemu-user 10.2.4: v2-work/difftest/
- baseReqs audit (LLVM feature oracle): v2-work/BaseReqs.proposed.lean
- mission D inventory: ~/claude/aes-gcm-openssl-aarch64-allcpu (local git)

Next: combine the groups into `Def_Arm64V2_Isa.lean` (`isa := simdScalar.append simdElem ...`), apply the audited
baseReqs, run the full differential suite, then the dry run of the new bundles on prove2.me (private probe prefix).

## Group results
- SimdLane DONE (2026-11-30): LD2-4/ST2-4 single, LD3/ST3, LD2R-LD4R, all forms; laneShape accepts exactly LLVM's 816
  valid words of the 1536-word class; 16 corpus words decode. Known gap (fails closed, no corpus word): ST3
  single post-index (e.g. 0x0d9f2c20) is grabbed by v1's st1SinglePost branch, which raises "unsupported", so
  the extension never sees it. Fix would need a v2 override of v1-decoded-but-always-faulting words; deferred.
- CryptoSm DONE (2026-11-30): SM3PARTW1/2, SM3SS1, SM3TT1A/1B/2A/2B, SM4E, SM4EKEY; 270/270 corpus words; GB/T SM4
  example and SM3("abc") pass end to end; class boundaries complete (v1 xor ext). ASL written from memory and the
  SM4 S-box copied from Debian's libcrypto: the differential run must cover SM3SS1 lane zeroing, rd = rn
  aliasing, and the whole S-box.
- SimdElem DONE (2026-11-30): integer, SQDMxx/SQRDMxx/SQRDMLAH (ASIMDRDM), SDOT/UDOT (ASIMDDP), FMUL/FMULX/FMLA/FMLS
  h/s/d, vector + scalar; 422/422 corpus words; 6,144-word sweep matches llvm-mc. Left out (none): FMLAL/FMLSL,
  FCMLA, I8MM, BF16, FP8. New trusted conventions to push in the differential run: vector FP flags ORed over lanes
  (v1 had no vector FP), fp16 through v1's Float code, fpMulX, FMLS NaN sign (FPCR.AH = 0).
- SimdScalar DONE (2026-11-30): shift-imm, three-same, three-different, two-reg-misc, FP pairwise (U=1); 167/167
  corpus words incl. shl d8,d8,#56; exactly LLVM's 1939 valid non-FP16 words of the 9088-word classes; all run.
  Left out: FP16 scalar forms, scalar SQRDMLAH (three-same-extra class). From memory of the ASL, to push in the
  differential run: FRECPE/FRSQRTE tables and special cases, FRECPS/FRSQRTS, FCVTXN round-to-odd, FABD NaN sign.
- baseReqs AUDITED + APPLIED (2026-11-30): oracles LLVM 21 (feature removal, 118 features) and QEMU 10.2.4 on 13 CPU
  models, 709,926 v1-decodable words. No under-gating of any word v1 executes. 11 latent groups (v1 decodes,
  evaluator refuses: FJCVTZS, FPRCVT, BFCVT, FRINT32/64, BFCVTN, FP8 cvt, FMLAL, FAMAX/MIN, FSCALE, FP16 across-lanes
  and imm-shift) now gated; Hwcap gained FPRCVT (hwcap 34, post-6.12), FAMINMAX (hwcap2 50), F8CVT (hwcap2 51).
  Design note from the audit: v1 decodes whole classes and refuses forms in the evaluator, so no extension can
  ever implement those words (also ST3 single post-index); fails closed. A v2 "override of always-faulting v1
  words" mechanism would fix it; not needed for mission D.
- DIFFERENTIAL TEST DONE (2026-11-30): qemu-user 10.2.4 (reference) + Unicorn 2.1.4, harness v2-work/difftest (README,
  RESULTS.md), Lean exe `diffstep`. v1 classes 40k cases, groups 20k-80k each, isa 40k, targeted runs on every
  from-memory area (FRECPE/FRSQRTE, FRECPS/FRSQRTS, FCVTXN, FMULX, fp16 by element, all 256 SM4 S-box entries x 4
  positions with Rd=Rn): 0 value mismatches, 0 "v2 executes, emulator faults". Gating: qemu SIGILL exactly when the
  HWCAP bit is clear, and v2 gated with the model's bits agrees on 44 words x 13 models and 30k isa cases.
  Fail-closed gaps: v1 has NO vector FP arithmetic; scalar FP16 three-same/two-reg-misc, non-element SQRDMLAH and
  vector SDOT/UDOT not decoded; ST2-4 single post-index captured by v1's st1SinglePost.
- PRIVATE DRY RUN PASSED (2026-11-30): all 10 v2 bundles accepted by prove2.me's compile + scanner under prefix
  P2mProbeArm64V2_ (dryrun/state-v2.json has the ids; deprecate them, naming the real bundles, after real publication).

## Next
1. Publish the 10 `Def_Arm64V2_*` bundles for real (as part of mission D's drafting; README section for v2 first),
   and the transfer theorems as standalone statements (Arm64.V2.subroutine_ok_of_v1_full, subroutine_ok_mono).
   DONE: bundles published 2026-11-30; transfer theorems published 2026-12-02 (94fe92eb, 613be0c6) and proved
   (submissions 7d41f3fd, 4b5cd3e7 ACCEPTED); records in p2m-standalone/arm64-semantics-v2.
2. Mission D drafting in ~/claude/aes-gcm-openssl-aarch64-allcpu (item list AGREED 2026-11-30; see its ITEMS.md,
   DECISIONS.md, RESUME.md), in a fresh session.
