# Differential test: `Glibc.strtoulRun` against glibc's `strtoul`

2026-12-01. 2,954 cases (`cases.tsv`: 211 strings × 14 bases, including empty, white space, signs,
`0x`/`0X` with and without hex digits, octal, letters up to base 36, values at and past 2^64 − 1 in
bases 8, 10, 16 and 36, bytes ≥ 0x80, and the bases −2^31, −2, −1, 1, 37, 100, 2^31 − 1).

- `c_strtoul.c`: calls `strtoul(s, &end, base)` with `errno` preset to a sentinel and `end` preset to
  a sentinel pointer; prints value, errno (−1 if unchanged), end − s (−1 if `*endptr` not written).
  **Build with `-std=gnu11`**: under GCC's default C23 mode glibc's headers redirect `strtoul` to
  `__isoc23_strtoul`, which also accepts `0b`/`0B` (that build differed on exactly the four `0b`
  cases). Debian's `armcap.o` calls plain `strtoul`.
- `StrtoulDiff.lean`: the same output from `Glibc.strtoulRun` with C-locale white space.

Run:
```
python3 -c "L=open('cases.tsv').read().split('\n'); open('cases_c.txt','w').write('\n'.join((l.split('\t')[0] or '-')+' '+l.split('\t')[1] for l in L if l)+'\n')"
gcc -std=gnu11 -O1 -o c_strtoul c_strtoul.c && LC_ALL=C ./c_strtoul cases_c.txt > c.out
(cd ../.. && lake env lean --run LibcTests/strtoul/StrtoulDiff.lean LibcTests/strtoul/cases.tsv) > lean.out   # after `lake build` at the root
paste c.out lean.out | awk -F'\t' '$1!=$4||$2!=$5||$3!=$6' | wc -l     # 0
```
Result: **0 mismatches**, against glibc 2.42 (x86_64), whose `stdlib/strtol_l.c` is byte-identical
to 2.41's (Debian trixie). Locales other than C were not tested; glibc uses the locale only for
`isspace` (`ISSPACE` with `loc`; `ISALPHA`, `TOUPPER` use the C locale object), which is the contract's
parameter.
