# Debian packages used by run_arm64.sh; the SHA-256 of 2.44-7 and 1.2.6-2 are those of sid's Packages file on 2026-12-31.
get libc6-2.44-7 main/g/glibc/libc6_2.44-7_arm64.deb 279deca7663df1440c912fef0d6745434ef9f2d2bb91b3e494f801f5e68e40ed
get libc6-2.41-12-deb13u6 main/g/glibc/libc6_2.41-12+deb13u6_arm64.deb ebcfd639bfc151e63d4826ea573aebc2a1cda2e0558b544fe712ea0fbd58ac30
get musl-1.2.6-2 main/m/musl/musl_1.2.6-2_arm64.deb 83df8af1f4f12ccd355d16edbf18f49d4407a31a076d7642a9a2a53b91f85409
GLIBCS="libc6-2.44-7 libc6-2.41-12-deb13u6"; MUSLS="musl-1.2.6-2"; MUSL_LD=/usr/lib/aarch64-linux-musl/libc.so
