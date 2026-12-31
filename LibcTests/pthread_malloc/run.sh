#!/bin/sh
# Run test.c against musl and glibc (x86_64 here: the claims are C-level and the errno numbers are the
# same on AArch64), and report sizeof(pthread_mutex_t) on AArch64 for both from a compiled object.
set -eu
cd "$(dirname "$0")"
Z=${ZIG:-/nix/store/p3jg4qds0w03309wkbp19yylmr3pmd5i-zig-0.16.0/bin/zig}
NM=${NM:-nm}
T=$(mktemp -d)
# Not `zig cc -target x86_64-linux-musl`: zig 0.16 replaces musl's allocator and string functions by its own (lib/zig/c/malloc.zig).
M=${MUSL:-/nix/store/lnlf2z9cbwpsfyxiwcjx8rxb68k5gh78-musl-static-x86_64-unknown-linux-musl-1.2.5}
I=${MUSL_INCLUDE:-$(ls -d /nix/store/*musl-static-x86_64-unknown-linux-musl-1.2.5-dev/include | head -1)}
echo "== musl 1.2.5 (x86_64, static)"
gcc -w -O0 -fno-builtin -fno-stack-protector -nostdinc -isystem "$I" -isystem "$(gcc -print-file-name=include)" -c test.c -o "$T/t.o"
gcc -static -nostdlib -no-pie "$M/lib/crt1.o" "$M/lib/crti.o" "$T/t.o" "$M/lib/libc.a" "$(gcc -print-libgcc-file-name)" "$M/lib/crtn.o" -o "$T/t"
nm "$T/t" | grep -q __malloc_alloc_meta || { echo "not musl's allocator"; exit 1; }
"$T/t"
t=x86_64-linux-gnu; echo "== $t"; "$Z" cc -target $t -O0 -fno-builtin test.c -o "$T/t" && "$T/t"
printf '#include <pthread.h>\npthread_mutex_t m;\n' > "$T/m.c"
for t in aarch64-linux-musl aarch64-linux-gnu; do
  "$Z" cc -target $t -c "$T/m.c" -o "$T/m.o"
  echo "$t: sizeof(pthread_mutex_t) = $(( 0x$("$NM" -S "$T/m.o" | awk '$4 == "m" {print $2}') ))"
done
rm -rf "$T"
