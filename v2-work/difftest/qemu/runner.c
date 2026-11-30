// qemu-user backend of the v2 differential tester: runs one instruction word per input line on
// the (emulated) CPU and prints the resulting state in diffstep's output format.
// Build: see build.sh. Run: qemu-aarch64 -cpu <model> ./runner < cases > results
//        qemu-aarch64 -cpu <model> ./runner --hwcap      (prints AT_HWCAP / AT_HWCAP2)
#define _GNU_SOURCE
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/auxv.h>
#include <sys/mman.h>
#include <ucontext.h>

#define TRAMP 0x300000000ull
#define PAGE 4096
#define CTX (TRAMP + PAGE)

extern char tramp_start[], tramp_end[], tramp_testword[], tramp_recover[];

static volatile int g_sig;
static volatile uint64_t g_addr, g_pc;

static void handler(int sig, siginfo_t *si, void *ucv) {
  ucontext_t *uc = ucv;
  g_sig = sig;
  g_addr = (uint64_t)si->si_addr;
  g_pc = uc->uc_mcontext.pc;
  uc->uc_mcontext.pc = TRAMP + (uint64_t)(tramp_recover - tramp_start);
}

static int hexval(int c) {
  if (c >= '0' && c <= '9') return c - '0';
  if (c >= 'a' && c <= 'f') return c - 'a' + 10;
  if (c >= 'A' && c <= 'F') return c - 'A' + 10;
  return 0;
}
static uint64_t hex64(const char *s) { uint64_t v = 0; while (*s) v = v * 16 + hexval(*s++); return v; }
// 128-bit hex into 16 little-endian bytes.
static void hex128(const char *s, uint8_t out[16]) {
  memset(out, 0, 16);
  size_t n = strlen(s);
  for (size_t i = 0; i < n && i < 32; i++) {
    int d = hexval(s[n - 1 - i]);
    out[i / 2] |= (uint8_t)(d << (4 * (i % 2)));
  }
}

static char line[1 << 20];
static char *fields[80];
static uint8_t init_mem[64 * PAGE];

int main(int argc, char **argv) {
  if (argc > 1 && !strcmp(argv[1], "--hwcap")) {
    printf("%016lx %016lx\n", getauxval(AT_HWCAP), getauxval(AT_HWCAP2));
    return 0;
  }
  void *t = mmap((void *)TRAMP, 2 * PAGE, PROT_READ | PROT_WRITE | PROT_EXEC,
                 MAP_PRIVATE | MAP_ANONYMOUS | MAP_FIXED_NOREPLACE, -1, 0);
  if (t != (void *)TRAMP) { perror("mmap tramp"); return 1; }
  memcpy(t, tramp_start, (size_t)(tramp_end - tramp_start));
  static char altstack[1 << 16];
  stack_t ss = { .ss_sp = altstack, .ss_size = sizeof altstack, .ss_flags = 0 };
  sigaltstack(&ss, 0);
  struct sigaction sa;
  memset(&sa, 0, sizeof sa);
  sa.sa_sigaction = handler;
  sa.sa_flags = SA_SIGINFO | SA_ONSTACK;
  int sigs[] = { SIGILL, SIGSEGV, SIGBUS, SIGFPE, SIGTRAP };
  for (int i = 0; i < 5; i++) sigaction(sigs[i], &sa, 0);
  uint32_t *word = (uint32_t *)(TRAMP + (tramp_testword - tramp_start));
  uint64_t *ctx = (uint64_t *)CTX;
  int (*entry)(void) = (int (*)(void))TRAMP;

  while (fgets(line, sizeof line, stdin)) {
    size_t L = strlen(line);
    while (L && (line[L - 1] == '\n' || line[L - 1] == '\r' || line[L - 1] == ' ')) line[--L] = 0;
    if (!L) continue;
    int nf = 0;
    for (char *p = strtok(line, " "); p && nf < 80; p = strtok(0, " ")) fields[nf++] = p;
    if (nf < 73) { printf("%s badinput\n", fields[0]); fflush(stdout); continue; }
    // id word pc x0..x30 sp nzcv fpsr v0..v31 membase perms woff whex
    uint64_t membase = hex64(fields[69]);
    const char *perms = fields[70];
    int np = (int)strlen(perms);
    uint64_t woff = hex64(fields[71]);
    const char *wh = fields[72];
    size_t wn = strlen(wh) / 2;
    size_t rlen = (size_t)np * PAGE;
    if (mmap((void *)membase, rlen, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS | MAP_FIXED, -1, 0)
        != (void *)membase) { perror("mmap data"); return 1; }
    memset(init_mem, 0, rlen);
    for (size_t i = 0; i < wn && woff + i < rlen; i++)
      init_mem[woff + i] = (uint8_t)(hexval(wh[2 * i]) * 16 + hexval(wh[2 * i + 1]));
    memcpy((void *)membase, init_mem, rlen);
    for (int i = 0; i < np; i++) {
      void *pg = (void *)(membase + (uint64_t)i * PAGE);
      switch (perms[i]) {
      case 'r': mprotect(pg, PAGE, PROT_READ); break;
      case 'n': mprotect(pg, PAGE, PROT_NONE); break;
      case 'u': munmap(pg, PAGE); break;
      default: break;
      }
    }
    for (int i = 0; i < 31; i++) ctx[i] = hex64(fields[3 + i]);
    ctx[31] = hex64(fields[34]);
    ctx[32] = hex64(fields[35]) << 28;
    ctx[33] = hex64(fields[36]);
    ctx[34] = 0;  // FPCR
    for (int i = 0; i < 32; i++) hex128(fields[37 + i], (uint8_t *)CTX + 0x120 + 16 * i);
    *word = (uint32_t)hex64(fields[1]);
    __builtin___clear_cache((char *)word, (char *)(word + 2));
    g_sig = 0;
    int r = entry();
    char status[96];
    uint64_t pc;
    if (r == 0) {
      snprintf(status, sizeof status, "ok");
      pc = (uint64_t)word + 4;
    } else {
      snprintf(status, sizeof status, "sig:%d:%llx", g_sig, (unsigned long long)g_addr);
      pc = g_pc;
    }
    printf("%s %s %016llx", fields[0], status, (unsigned long long)pc);
    for (int i = 0; i < 31; i++) printf(" %016llx", (unsigned long long)ctx[i]);
    printf(" %016llx %x %08llx", (unsigned long long)ctx[31], (unsigned)((ctx[32] >> 28) & 15),
           (unsigned long long)(ctx[33] & 0xffffffffu));
    for (int i = 0; i < 32; i++) {
      uint8_t *v = (uint8_t *)CTX + 0x120 + 16 * i;
      putchar(' ');
      for (int j = 15; j >= 0; j--) printf("%02x", v[j]);
    }
    // Memory diffs (pages that are still mapped).
    int any = 0;
    putchar(' ');
    for (int i = 0; i < np; i++) {
      if (perms[i] == 'u') continue;
      uint8_t *pg = (uint8_t *)(membase + (uint64_t)i * PAGE);
      mprotect(pg, PAGE, PROT_READ | PROT_WRITE);
      for (int k = 0; k < PAGE; k++) {
        size_t off = (size_t)i * PAGE + k;
        if (pg[k] != init_mem[off]) {
          printf("%s%04zx:%02x", any ? "," : "", off, pg[k]);
          any = 1;
        }
      }
    }
    if (!any) putchar('-');
    putchar('\n');
    fflush(stdout);
    munmap((void *)membase, rlen);
  }
  return 0;
}
