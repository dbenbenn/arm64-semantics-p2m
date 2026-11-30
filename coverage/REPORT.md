# Decode coverage of the Arm64 semantics on Debian trixie arm64 libraries (2026-11-30)

Corpus: the AArch64 shared libraries of libc6 2.41-12+deb13u5 (glibc, libm, libmvec, ld.so, ...; gconv modules
excluded), libssl3t64 3.5.9-1~deb13u1 (libcrypto, libssl), libsodium26 1.0.22-2, zlib1g, libgmp10, libgcrypt20,
libzstd1, liblzma5. Packages fetched from deb.debian.org and checked against the sha256 in B's gpgv-verified
Packages index (`aes-gcm-openssl-aarch64/Implementation/debian/build/Packages-trixie.xz`).

Method: `tools/disasm_words.py` disassembles every executable section with llvm-objdump 21 (`--mattr=+all`;
words it does not recognise, `<unknown>`/`.word`, are literal pools and padding and are skipped);
`tools/DecodeCorpus.lean` runs the semantics' `Arm64.decode` on every distinct word. Result:
1,894,848 instructions, 354,625 distinct words, **3,316 distinct words (9,072 instructions) undecodable**.
Decoding is all this checks: a decoded instruction's evaluation is not tested here.

| group | instructions | distinct | mnemonics (most frequent first) | where |
|---|---|---|---|---|
| SVE / SVE2 / SME | 6651 | 2400 | str/ldr (z, p, za), mov, fmad, fmla, movprfx, ld1r*, zip1/2, ptrue, addvl, ... | libmvec, libc (string ifuncs), libcrypto |
| SM3 / SM4 (crypto ext.) | 1286 | 270 | sm4e, sm4ekey, sm3ss1, sm3tt1a/1b/2a/2b, sm3partw1/2 | libcrypto, libgcrypt |
| AdvSIMD by element | 602 | 422 | umlal, umull, umlsl2 (`v.s[i]`), fmla, fmul, fmls | libcrypto, libmvec |
| AdvSIMD scalar | 305 | 167 | ushr, sshr, shl, add, neg, ushl, cmge/cmeq #0 (on `d` registers), ucvtf, scvtf, fcvtzs, fcvtzu, fabd | libc, libm, libcrypto, libssl, libsodium, libgcrypt, libgmp, liblzma, libzstd |
| MTE | 141 | 22 | ldg, stg, stzg, st2g, stz2g, irg, gmi, dc gzva | libc malloc |
| AdvSIMD single-lane ld/st | 59 | 16 | ld4, st4 (`{...}[i]`) | libcrypto, libgcrypt |
| GCS | 9 | 3 | gcsss1, gcsss2, gcspopm | ld.so, libc |
| MOPS | 9 | 9 | cpyp/m/e, cpyfp/m/e, setp/m/e | libc memcpy/memset |
| other | 10 | 7 | udf, stlr, ldxrh, ldrab, cbne, dc | single words; mostly likely data misread as code |

The SVE/SME, MTE, GCS and MOPS code is in variants glibc and OpenSSL select at run time by CPU feature; SM3/SM4 only
run for those ciphers. The AdvSIMD scalar, by-element and single-lane groups need no new architectural state.
The older AES-GCM kernels' only gap is `shl d8, d8, #56` (0x5f785508, in the scalar group).

Files: `work/undecodable.hex` (the 3,316 words), `work/words.tsv` (all distinct words: mnemonic, an example of the
operands, count, libraries). `debs/` and `x/` are the downloaded packages and their contents (not committed).

## Under v2 (2026-11-30)

`tools/DecodeCorpusV2.lean` decodes the 3,316 words with v2's `Arm64.V2.decode Arm64.V2.isa`: **875 now decode**
(AdvSIMD scalar 167, by element 422, single-lane ld/st 16, SM3/SM4 270), **2,441 still do not**
(`work/undecodable-v2.hex`): exactly the SVE/SME, MTE, GCS, MOPS and "other" rows above.
