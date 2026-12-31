/* Checks Def_Libc_Realloc against a C library. One line per check; exit 1 on failure. Build with -O0 -fno-builtin: at higher levels
   the compiler reasons about malloc and errno itself. Arguments: seed, number of random calls. */
#include <errno.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/resource.h>

static int fails;
#define CHECK(c, msg) do { int ok_ = (c); printf("%s %s\n", ok_ ? "ok  " : "FAIL", msg); if (!ok_) fails++; } while (0)
static uint64_t st;
static uint64_t rnd(void) { st ^= st << 13; st ^= st >> 7; st ^= st << 17; return st; }
/* Small sizes mostly, some large enough for mmap and mremap. */
static size_t size(void) { switch (rnd() % 16) { case 0: return 0; case 1: return rnd() % 3000000; case 2: case 3: return rnd() % 70000; default: return rnd() % 600; } }
static int in_user_space(void *q, size_t n) { return (uintptr_t)q % 16 == 0 && (uintptr_t)q + n <= (uintptr_t)1 << 48; }

enum { SLOTS = 64 };
struct slot { unsigned char *p, *copy; size_t n; };

int main(int argc, char **argv) {
  st = strtoull(argv[1], 0, 0) * 0x9e3779b97f4a7c15u | 1;
  long calls = atol(argv[2]), blocks = 0, moved = 0, same = 0, null0 = 0, block0 = 0, nullnz = 0, bad = 0;
  static struct slot s[SLOTS];
  volatile size_t huge = SIZE_MAX - 4096, half = (size_t)1 << 63, big = (size_t)1 << 47;
  size_t too_big[3] = { huge, half, big };
  for (long i = 0; i < calls; i++) {
    struct slot *x = &s[rnd() % SLOTS];
    size_t n = rnd() % 50 == 0 ? too_big[rnd() % 3] : size();
    errno = 0;
    unsigned char *old = x->p, *q = realloc(old, n);
    int e = errno;
    if (!q) {
      if (n) { nullnz++; bad += e == 0; if (old) bad += memcmp(old, x->copy, x->n) != 0; continue; }
      null0++;
      if (old) { free(x->copy); x->p = x->copy = 0; x->n = 0; }   /* freed or not: the contract does not say, so never touch it again */
      continue;
    }
    if (n == 0) block0++;
    blocks++; if (old) { if (q == old) same++; else moved++; }
    size_t keep = n < x->n ? n : x->n;
    bad += !in_user_space(q, n) || (keep && memcmp(q, x->copy, keep) != 0);
    for (size_t k = 0; k < n; k++) q[k] = (unsigned char)(rnd() >> 20);
    x->copy = realloc(x->copy, n + 1); memcpy(x->copy, q, n); x->p = q; x->n = n;
    /* no other block changed */
    struct slot *y = &s[rnd() % SLOTS]; if (y->p) bad += memcmp(y->p, y->copy, y->n) != 0;
  }
  printf("     realloc: %ld blocks (%ld moved, %ld at the old address), %ld null for a nonzero size, size 0: %ld null, %ld block\n", blocks, moved, same, nullnz, null0, block0);
  CHECK(bad == 0, "realloc: content, alignment, address, errno, failure keeps the old block, other blocks unchanged");
  long dbad = 0;
  for (long i = 0; i < calls / 10; i++) {
    size_t n = rnd() % 5 ? rnd() % 100 : rnd() % 20000;
    char *t = malloc(n + 1), *c = malloc(n + 1);
    for (size_t k = 0; k < n; k++) t[k] = 1 + rnd() % 255;
    t[n] = 0; memcpy(c, t, n + 1);
    char *d = strdup(t);
    dbad += !d || d == t || !in_user_space(d, n + 1) || memcmp(d, c, n + 1) || memcmp(t, c, n + 1);
    if (d) memset(d, 7, n + 1);
    free(d); free(t); free(c);
  }
  CHECK(dbad == 0, "strdup: a new writable block with the string and its NUL, the original unchanged");
  /* Out of memory: strdup and a growing realloc fail, with errno, and keep what they were given. */
  size_t N = 200u << 20;
  char *t = malloc(N); memset(t, 'a', N - 1); t[N - 1] = 0;
  struct rlimit r = { 256u << 20, 256u << 20 }; setrlimit(RLIMIT_AS, &r);
  errno = 0; char *d = strdup(t); int e = errno;
  CHECK(!d && e == ENOMEM && strlen(t) == N - 1, "strdup out of memory: null, ENOMEM, string kept");
  errno = 0; d = realloc(t, 2 * N); e = errno;
  CHECK(!d && e == ENOMEM && t[0] == 'a' && strlen(t) == N - 1, "realloc out of memory: null, ENOMEM, block kept");
  printf("%d failures\n", fails);
  return fails != 0;
}
