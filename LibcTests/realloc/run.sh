#!/bin/sh
# test.c against glibc and against musl's own code. Do not use `zig cc -target *-musl` here: zig 0.16 replaces musl's allocator and string
# functions by its own (lib/zig/c/malloc.zig). MUSL is a static musl (lib/libc.a, lib/crt1.o, include).
set -eu; cd "$(dirname "$0")"
M=${MUSL:-/nix/store/lnlf2z9cbwpsfyxiwcjx8rxb68k5gh78-musl-static-x86_64-unknown-linux-musl-1.2.5}
I=${MUSL_INCLUDE:-$(ls -d /nix/store/*musl-static-x86_64-unknown-linux-musl-1.2.5-dev/include 2>/dev/null | head -1)}
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
gcc -w -O0 -fno-builtin -D_GNU_SOURCE test.c -o "$T/glibc"
gcc -w -O0 -fno-builtin -D_GNU_SOURCE -fno-stack-protector -static -nostdinc -isystem "$I" -isystem "$(gcc -print-file-name=include)" -c test.c -o "$T/m.o"
gcc -static -nostdlib -no-pie "$M/lib/crt1.o" "$M/lib/crti.o" "$T/m.o" "$M/lib/libc.a" "$(gcc -print-libgcc-file-name)" "$M/lib/crtn.o" -o "$T/musl"
nm "$T/musl" | grep -q -e __malloc_alloc_meta -e __libc_malloc_impl || { echo "not musl's allocator"; exit 1; }
for l in glibc musl; do c=200000; [ $l = musl ] && c=10000; for s in 1 2 3 4; do timeout 60 "$T/$l" $s $c > "$T/$l.$s" 2>&1 || echo "exit $?" >> "$T/$l.$s" & done; done; wait
echo "== $(ldd --version | head -1)"; cat "$T"/glibc.?; echo "== musl $(basename "$M")"; cat "$T"/musl.?
