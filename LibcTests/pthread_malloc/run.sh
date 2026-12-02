#!/bin/sh
# Run test.c against musl and glibc (x86_64 here: the claims are C-level and the errno numbers are the
# same on AArch64), and report sizeof(pthread_mutex_t) on AArch64 for both from a compiled object.
set -eu
cd "$(dirname "$0")"
Z=${ZIG:-/nix/store/p3jg4qds0w03309wkbp19yylmr3pmd5i-zig-0.16.0/bin/zig}
NM=${NM:-/nix/store/vravw6d9gh8vmbmmfs5qbgq4nqrmi2y5-llvm-21.1.8/bin/llvm-nm}
T=$(mktemp -d)
for t in x86_64-linux-musl x86_64-linux-gnu; do
  echo "== $t"; "$Z" cc -target $t -O0 -fno-builtin test.c -o "$T/t" && "$T/t"
done
printf '#include <pthread.h>\npthread_mutex_t m;\n' > "$T/m.c"
for t in aarch64-linux-musl aarch64-linux-gnu; do
  "$Z" cc -target $t -c "$T/m.c" -o "$T/m.o"
  echo "$t: sizeof(pthread_mutex_t) = $(( 0x$("$NM" -S "$T/m.o" | awk '{print $2}') ))"
done
rm -rf "$T"
