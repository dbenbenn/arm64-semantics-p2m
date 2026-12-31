#!/bin/sh
# test.c against glibc and musl's own code (not zig's, see ../realloc/run.sh or ../pthread_malloc/run.sh).
set -eu; cd "$(dirname "$0")"
M=${MUSL:-/nix/store/lnlf2z9cbwpsfyxiwcjx8rxb68k5gh78-musl-static-x86_64-unknown-linux-musl-1.2.5}
I=${MUSL_INCLUDE:-$(ls -d /nix/store/*musl-static-x86_64-unknown-linux-musl-1.2.5-dev/include | head -1)}
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
gcc -w -O0 -fno-builtin -D_GNU_SOURCE test.c -o "$T/glibc"
gcc -w -O0 -fno-builtin -D_GNU_SOURCE -fno-stack-protector -nostdinc -isystem "$I" -isystem "$(gcc -print-file-name=include)" -c test.c -o "$T/m.o"
gcc -static -nostdlib -no-pie "$M/lib/crt1.o" "$M/lib/crti.o" "$T/m.o" "$M/lib/libc.a" "$(gcc -print-libgcc-file-name)" "$M/lib/crtn.o" -o "$T/musl"
for l in glibc musl; do for s in 1 2 3 4; do { timeout 60 "$T/$l" $s; echo "exit $?"; } > "$T/$l.$s" 2>&1 & done; done; wait
for l in glibc musl; do echo "== $l"; [ $l = glibc ] && ldd --version | head -1 || basename "$M"; cat "$T/$l".?; done
