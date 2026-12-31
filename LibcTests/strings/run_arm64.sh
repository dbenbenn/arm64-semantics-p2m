#!/bin/sh
# test.c under qemu-aarch64 against the arm64 string functions of Debian's own libc6 and musl packages (hand-written assembly in glibc).
# The program is linked dynamically, so the functions come from the package's libc, not from zig; the check below makes sure of it.
set -eu; cd "$(dirname "$0")"
Z=${ZIG:-/nix/store/a1g10ybgk4d7xb0345gpin6wlb7zz95z-zig-0.16.0/bin/zig}; C=${DEBS:-${XDG_CACHE_HOME:-$HOME/.cache}/arm64-libc-debs}; mkdir -p "$C"
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT; export ZIG_GLOBAL_CACHE_DIR="$C/zig" ZIG_LOCAL_CACHE_DIR="$T/zl"
F="memcmp memchr strlen strcmp stpcpy wcslen"
get() { # name, path, sha256
  [ -f "$C/$1.deb" ] || curl -sf "https://deb.debian.org/debian/pool/$2" -o "$C/$1.deb"
  echo "$3  $C/$1.deb" | sha256sum -c --quiet || exit 1
  mkdir "$T/$1"; (cd "$T/$1"; ar p "$C/$1.deb" data.tar.xz | tar xJ)
}
build() { # target, output
  "$Z" cc -w -O0 -fno-builtin -fno-sanitize=all -D_GNU_SOURCE -target "$1" -dynamic test.c -o "$2"
  for f in $F; do nm -D "$2" | grep -Eq " U $f(@|\$)" || { echo "$2: $f is not imported"; exit 1; }; done
}
. ./arm64-debs.sh
build aarch64-linux-gnu.2.36 "$T/gnu"; build aarch64-linux-musl "$T/mus"
go() { # package, program, loader path relative to the package root, library path
  for s in 1 2 3 4; do { timeout 600 qemu-aarch64 "$T/$1$3" --library-path "$T/$1$4" "$T/$2" $s; echo "exit $?"; } > "$T/$1.$s" 2>&1 & done
}
for p in $GLIBCS; do go $p gnu /usr/lib/aarch64-linux-gnu/ld-linux-aarch64.so.1 /usr/lib/aarch64-linux-gnu; done
for p in $MUSLS; do go $p mus "$MUSL_LD" /usr/lib/aarch64-linux-musl; done
wait
for p in $GLIBCS $MUSLS; do echo "== $p arm64, $(qemu-aarch64 --version | head -1)"; cat "$T/$p".?; done
