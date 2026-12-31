/* Checks Def_Libc_Strings against a C library: every buffer ends just before a page that cannot be read, so reading past what the contract
   shows stops the program. Build with -O0 -fno-builtin. Argument: seed. */
#include <errno.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <wchar.h>

static uint64_t st;
static uint64_t rnd(void) { st ^= st << 13; st ^= st >> 7; st ^= st << 17; return st; }
static long bad[6], runs[6];
static const char *name[6] = { "memcmp", "memchr", "strlen", "strcmp", "stpcpy", "wcslen" };
#define CHECK(f, c) do { runs[f]++; if (!(c)) bad[f]++; } while (0)
enum { PAGES = 3, SIZE = PAGES * 4096 };
/* SIZE bytes followed by an unreadable page. */
static unsigned char *map(void) {
  unsigned char *p = mmap(0, SIZE + 4096, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
  if (p == MAP_FAILED || mprotect(p + SIZE, 4096, PROT_NONE)) exit(2);
  return p + SIZE;
}
static int sign(long x) { return (x > 0) - (x < 0); }
static int diff(const unsigned char *a, const unsigned char *b, size_t n) { for (size_t i = 0; i < n; i++) if (a[i] != b[i]) return sign((int)a[i] - b[i]); return 0; }
static size_t len(void) { return rnd() % 4 ? rnd() % 70 : rnd() % 5000; }
/* Few different bytes, so that long common parts and high bytes occur. */
static unsigned char byte(void) { static const unsigned char v[4] = { 1, 0x7f, 0x80, 0xff }; return rnd() % 8 ? 'a' : v[rnd() % 4]; }

int main(int argc, char **argv) {
  st = strtoull(argv[1], 0, 0) * 0x9e3779b97f4a7c15u | 1;
  unsigned char *ea = map(), *eb = map(), *ed = map();
  static unsigned char old[SIZE];
  volatile size_t sizes[3] = { SIZE_MAX, SIZE_MAX / 2, 1u << 31 };
  errno = 77;
  for (int k = 0; k < 60000; k++) {
    size_t n = len(), m = rnd() % 3 ? n : len();
    unsigned char *a = ea - n, *b = eb - m;
    for (size_t i = 0; i < n; i++) a[i] = rnd() % 200 ? byte() : 0;
    for (size_t i = 0; i < m; i++) b[i] = i < n && rnd() % 100 ? a[i] : byte();
    size_t c = n < m ? n : m;
    CHECK(0, sign(memcmp(a, b, c)) == diff(a, b, c) && memcmp(a, a, n) == 0);
    if (n) { size_t o = rnd() % n; CHECK(0, sign(memcmp(a, a + o, n - o)) == diff(a, a + o, n - o)); }
    /* memchr: all n bytes there, or a size beyond the end with a match; c with high bits set */
    int ch = byte(); size_t i = 0; while (i < n && a[i] != (unsigned char)ch) i++;
    int wide = ch | (int)(rnd() << 8);
    CHECK(1, memchr(a, wide, n) == (i < n ? a + i : 0));
    if (i < n) CHECK(1, memchr(a, wide, sizes[rnd() % 3]) == a + i);
    /* strings: NUL in the last byte */
    if (!n || !m) continue;
    for (size_t j = 0; j < n; j++) if (!a[j]) a[j] = 0xfe;
    a[n - 1] = 0; b[m - 1] = 0; for (size_t j = 0; j + 1 < m; j++) if (!b[j]) b[j] = 0xfe;
    CHECK(2, strlen((char *)a) == n - 1);
    CHECK(3, sign(strcmp((char *)a, (char *)b)) == diff(a, b, c) && strcmp((char *)a, (char *)a) == 0);
    { size_t o = rnd() % n; CHECK(3, sign(strcmp((char *)a, (char *)a + o)) == diff(a, a + o, n - o)); }
    { unsigned char *d = ed - n; d[-1] = 0x5a; memcpy(old, a, n);
      CHECK(4, stpcpy((char *)d, (char *)a) == (char *)d + n - 1 && !memcmp(d, old, n) && !memcmp(a, old, n) && d[-1] == 0x5a); }
    { size_t w = 1 + n % 900; wchar_t *q = (wchar_t *)ed - w; for (size_t j = 0; j + 1 < w; j++) q[j] = (wchar_t)(1u << rnd() % 32); q[w - 1] = 0;
      CHECK(5, wcslen(q) == w - 1); }
  }
  { void *volatile z = 0; volatile size_t n0 = 0; unsigned char *e = ea; /* n = 0: null, and one past the end (unreadable) */
    CHECK(0, memcmp(z, z, n0) == 0 && memcmp(z, e, n0) == 0 && memcmp(e, z, n0) == 0 && memcmp(e, e, n0) == 0);
    CHECK(1, memchr(z, 0, n0) == 0 && memchr(e, 0, n0) == 0); }
  int changed = errno != 77, f = changed; // read before printf, which may set errno (isatty)
  for (int k = 0; k < 6; k++) { printf("%s %s: %ld checks, %ld failures\n", bad[k] ? "FAIL" : "ok  ", name[k], runs[k], bad[k]); f |= bad[k] != 0; }
  printf("errno %s\n", changed ? "CHANGED" : "unchanged");
  return f;
}
