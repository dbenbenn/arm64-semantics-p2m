// Native/qemu-user backend of the differential tester: runs one instruction word per input line
// on the CPU (real, or emulated by qemu-user) and prints the resulting state in diffstep's
// output format. Static aarch64-linux-musl, so the same binary runs under qemu-aarch64, on an
// Android phone (adb) or on a Linux board (ssh).
//
// Build: see build.sh. Run: [qemu-aarch64 -cpu <model>] ./runner [--pac-off] < cases > results
//        ./runner --hwcap      prints AT_HWCAP AT_HWCAP2 MIDR_EL1 (MIDR 0 without HWCAP_CPUID)
//        ./runner [--pac-off] --info   prints HWCAPs, MIDR and the enabled pointer-authentication keys
//
// Input line:  id word pc x0..x30 sp nzcv fpsr v0..v31 membase perms woff winhex [tpidr]
// Output line: id status pc x0..x30 sp nzcv fpsr v0..v31 mem tpidr
//   status `ok`: the instruction completed and the next fetch happened at `pc` (the PC after
//   the step: pc+4, or a branch target). `sig:N:ADDR`: the instruction itself faulted (signal N,
//   si_addr ADDR); the register fields are then the input state. `harness:...`: a harness
//   problem (bad PC placement, a fault in the pad), not a result.
//
// Layout. The trampoline (tramp.S) sits at TRAMP, far from the default test PC (out of reach of
// every PC-relative branch) and from any address a base register plus offset is likely to form
// (an early version at 0x200000000 was overwritten by a store with base 0x1ffffffff); its code
// page is read-only. The test word is written at `pc` on a code region of three
// pages, [pc&~0xfff) - 0x1000, +0x2000), filled with zero words (UDF #0) and read-only and
// executable while the word runs, except the last page (`slot`), which is RW and not executable. The trampoline branches to a pad just
// before the test word: `ldr x9, slot` (the test's x9) and, for a store-exclusive, a load-
// exclusive of the same size and address, so that the store's exclusive monitor is armed. After
// the test word, the next instruction fetch traps wherever it goes: UDF on the code pages
// (SIGILL), a non-executable or unmapped page (SIGSEGV), a misaligned PC (SIGBUS), or, for a
// branch to itself, the loop timer (SIGVTALRM). The handler sees a PC other than the test
// word's, records it as the landing PC, and resumes at tramp_save with every register as the
// instruction left them. A signal at the test word's own PC is a fault of the instruction.
//
// No page is ever writable and executable at once (W^X; hardened systems such as GrapheneOS refuse
// anonymous executable memory with EACCES). The trampoline's code page and the two code pages are
// MAP_SHARED views, read-only and executable, of a backing file (a memfd, or an unlinked file next
// to the runner where a memfd cannot be mapped executable); the runner writes them only through a
// second, read-write and non-executable view of the same file, then cleans and invalidates the caches
// for the executable addresses.
#define _GNU_SOURCE
#include <fcntl.h>
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/auxv.h>
#include <sys/mman.h>
#include <sys/prctl.h>
#include <sys/time.h>
#include <ucontext.h>
#include <unistd.h>

#define TRAMP 0x2c7a6c3000ull   // far from the test PCs and from sums of the edge values
#define PAGE 4096ull
#define CTX (TRAMP + PAGE)
#define CTX_PAD 0x3e0
#define CTX_TPIDR 0x3e8

#ifndef PR_PAC_SET_ENABLED_KEYS
#define PR_PAC_SET_ENABLED_KEYS 60
#define PR_PAC_GET_ENABLED_KEYS 61
#endif

extern char tramp_start[], tramp_end[], tramp_save[], tramp_recover[];

static volatile int g_sig, g_landed, g_padfault;
static volatile uint64_t g_addr, g_pc, g_tpidr;
static volatile uint64_t g_testpc, g_padlo;

static void handler(int sig, siginfo_t *si, void *ucv) {
  ucontext_t *uc = ucv;
  uint64_t pc = uc->uc_mcontext.pc;
  if (pc >= TRAMP && pc < TRAMP + 2 * PAGE && sig != SIGVTALRM) {
    // A fault in the trampoline itself (should never happen): report it, do not take it as a landing.
    g_sig = sig;
    g_addr = (uint64_t)si->si_addr;
    g_pc = pc;
    g_padfault = 2;
    uc->uc_mcontext.pc = TRAMP + (uint64_t)(tramp_recover - tramp_start);
    return;
  }
  if (sig == SIGVTALRM) {
    // Loop guard: only a branch to itself keeps the PC at the test word.
    if (pc != g_testpc) return;
  } else if (pc == g_testpc) {
    // The instruction faulted.
    g_sig = sig;
    g_addr = (uint64_t)si->si_addr;
    g_pc = pc;
    uc->uc_mcontext.pc = TRAMP + (uint64_t)(tramp_recover - tramp_start);
    return;
  }
  if (sig != SIGVTALRM && pc >= g_padlo && pc < g_testpc) {
    // A fault in the pad (only if the runner armed a monitor it should not have).
    g_sig = sig;
    g_addr = (uint64_t)si->si_addr;
    g_pc = pc;
    g_padfault = 1;
    uc->uc_mcontext.pc = TRAMP + (uint64_t)(tramp_recover - tramp_start);
    return;
  }
  // Landed: the instruction completed and the next fetch, at pc, trapped.
  uint64_t tp;
  __asm__ volatile("mrs %0, tpidr_el0" : "=r"(tp));
  g_tpidr = tp;
  g_landed = 1;
  g_pc = pc;
  g_sig = sig;
  uc->uc_mcontext.pc = TRAMP + (uint64_t)(tramp_save - tramp_start);
  uc->uc_mcontext.pstate &= ~(3ull << 10);  // PSTATE.BTYPE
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

static uint64_t read_midr(void) {
  if (!(getauxval(AT_HWCAP) & (1ul << 11))) return 0;  // HWCAP_CPUID
  uint64_t m;
  __asm__ volatile("mrs %0, midr_el1" : "=r"(m));
  return m;
}

static char line[1 << 20];
static char *fields[80];
static uint8_t init_mem[64 * PAGE];

static uint64_t code_lo;  // current code region [code_lo, code_lo + 3 pages), 0 if none

// Backing file of the executable pages: [0, PAGE) the trampoline's code, [PAGE, 3*PAGE) the two code
// pages. xrw is its writable view (never executable).
static int xfd = -1;
static uint8_t *xrw;
#define XTRAMP 0
#define XCODE PAGE

static int exec_mappable(int fd) {
  void *p = mmap(0, PAGE, PROT_READ | PROT_EXEC, MAP_SHARED, fd, 0);
  if (p == MAP_FAILED) return 0;
  munmap(p, PAGE);
  return 1;
}

static int open_backing(const char *argv0) {
  int fd = memfd_create("difftest-code", MFD_CLOEXEC);
  if (fd >= 0 && (ftruncate(fd, 3 * PAGE) || !exec_mappable(fd))) { close(fd); fd = -1; }
  if (fd < 0) {
    char path[4096];
    const char *sl = strrchr(argv0, '/');
    if (sl) snprintf(path, sizeof path, "%.*s/.difftest-code.%d", (int)(sl - argv0), argv0, (int)getpid());
    else snprintf(path, sizeof path, ".difftest-code.%d", (int)getpid());
    fd = open(path, O_RDWR | O_CREAT | O_EXCL | O_CLOEXEC, 0700);
    if (fd < 0) { perror("open code file"); return -1; }
    unlink(path);
    if (ftruncate(fd, 3 * PAGE) || !exec_mappable(fd)) { perror("code file not executable"); close(fd); return -1; }
  }
  xrw = mmap(0, 3 * PAGE, PROT_READ | PROT_WRITE, MAP_SHARED, fd, 0);
  if (xrw == MAP_FAILED) { perror("mmap code alias"); close(fd); return -1; }
  xfd = fd;
  return 0;
}

// The writable alias of an address on the two code pages.
static uint32_t *W(uint32_t *p) { return (uint32_t *)(xrw + XCODE + ((uint64_t)p - code_lo)); }

static int overlaps(uint64_t a, uint64_t alen, uint64_t b, uint64_t blen) { return a < b + blen && b < a + alen; }

// Map the three-page code region for pc. Returns 0 if pc cannot be placed there.
static int place_code(uint64_t pc, uint64_t membase, uint64_t rlen) {
  uint64_t lo = (pc & ~(PAGE - 1)) - PAGE;
  if (pc & 3) return 0;
  if (overlaps(lo, 3 * PAGE, membase, rlen) || overlaps(lo, 3 * PAGE, TRAMP, 2 * PAGE)) return 0;
  if (lo != code_lo) {
    if (code_lo) munmap((void *)code_lo, 3 * PAGE);
    code_lo = 0;
    void *p = mmap((void *)lo, 2 * PAGE, PROT_READ | PROT_EXEC, MAP_SHARED | MAP_FIXED_NOREPLACE, xfd, XCODE);
    if (p != (void *)lo) {
      if (p != MAP_FAILED) munmap(p, 2 * PAGE);
      return 0;
    }
    void *q = mmap((void *)(lo + 2 * PAGE), PAGE, PROT_READ | PROT_WRITE,
                   MAP_PRIVATE | MAP_ANONYMOUS | MAP_FIXED_NOREPLACE, -1, 0);
    if (q != (void *)(lo + 2 * PAGE)) {
      if (q != MAP_FAILED) munmap(q, PAGE);
      munmap(p, 2 * PAGE);
      return 0;
    }
    code_lo = lo;
  }
  memset(xrw + XCODE, 0, 2 * PAGE);          // UDF #0 everywhere (through the writable view)
  memset((void *)(lo + 2 * PAGE), 0, PAGE);  // slot page
  return 1;
}

// Is [a, a+n) readable in the data window?
static int readable(uint64_t a, uint64_t n, uint64_t membase, const char *perms, int np) {
  if (a < membase || a + n > membase + (uint64_t)np * PAGE || a + n < a) return 0;
  for (uint64_t p = (a - membase) / PAGE; p <= (a + n - 1 - membase) / PAGE; p++)
    if (perms[p] != 'w' && perms[p] != 'r') return 0;
  return 1;
}

int main(int argc, char **argv) {
  int pac_off = 0;
  for (int i = 1; i < argc; i++)
    if (!strcmp(argv[i], "--pac-off")) pac_off = 1;
  if (pac_off) {
    // Disable the instruction and data keys A and B: PACIA*/AUTIA*/... become NOPs, the
    // behaviour of a CPU without FEAT_PAuth (and of v1, which models the hint space as NOP).
    if ((getauxval(AT_HWCAP) & (1ul << 30)) && prctl(PR_PAC_SET_ENABLED_KEYS, 15, 0, 0, 0))
      fprintf(stderr, "runner: PR_PAC_SET_ENABLED_KEYS failed\n");
  }
  for (int i = 1; i < argc; i++) {
    if (!strcmp(argv[i], "--hwcap")) {
      printf("%016lx %016lx %016llx\n", getauxval(AT_HWCAP), getauxval(AT_HWCAP2), (unsigned long long)read_midr());
      return 0;
    }
    if (!strcmp(argv[i], "--info")) {
      int k = prctl(PR_PAC_GET_ENABLED_KEYS, 0, 0, 0, 0);
      printf("hwcap %016lx hwcap2 %016lx midr %016llx pac_enabled_keys %d\n", getauxval(AT_HWCAP),
             getauxval(AT_HWCAP2), (unsigned long long)read_midr(), k);
      return 0;
    }
  }
  if (open_backing(argv[0])) return 1;
  // tramp.S: one page of code, then one page of zeros (the context, CTX), which a fresh anonymous page
  // reproduces.
  if ((size_t)(tramp_end - tramp_start) != 2 * PAGE) { fprintf(stderr, "tramp.S layout changed\n"); return 1; }
  memcpy(xrw + XTRAMP, tramp_start, PAGE);
  void *t = mmap((void *)TRAMP, PAGE, PROT_READ | PROT_EXEC, MAP_SHARED | MAP_FIXED_NOREPLACE, xfd, XTRAMP);
  if (t != (void *)TRAMP) { perror("mmap tramp"); return 1; }
  void *t2 = mmap((void *)(TRAMP + PAGE), PAGE, PROT_READ | PROT_WRITE,
                  MAP_PRIVATE | MAP_ANONYMOUS | MAP_FIXED_NOREPLACE, -1, 0);
  if (t2 != (void *)(TRAMP + PAGE)) { perror("mmap tramp data"); return 1; }
  __builtin___clear_cache((char *)t, (char *)t + PAGE);
  static char altstack[1 << 16];
  stack_t ss = { .ss_sp = altstack, .ss_size = sizeof altstack, .ss_flags = 0 };
  sigaltstack(&ss, 0);
  struct sigaction sa;
  memset(&sa, 0, sizeof sa);
  sa.sa_sigaction = handler;
  sa.sa_flags = SA_SIGINFO | SA_ONSTACK;
  int sigs[] = { SIGILL, SIGSEGV, SIGBUS, SIGFPE, SIGTRAP, SIGVTALRM };
  for (int i = 0; i < 6; i++) sigaction(sigs[i], &sa, 0);
  uint64_t *ctx = (uint64_t *)CTX;
  int (*entry)(void) = (int (*)(void))TRAMP;

  while (fgets(line, sizeof line, stdin)) {
    size_t L = strlen(line);
    while (L && (line[L - 1] == '\n' || line[L - 1] == '\r' || line[L - 1] == ' ')) line[--L] = 0;
    if (!L) continue;
    int nf = 0;
    for (char *p = strtok(line, " "); p && nf < 80; p = strtok(0, " ")) fields[nf++] = p;
    if (nf < 73) { printf("%s badinput\n", fields[0]); fflush(stdout); continue; }
    uint32_t w = (uint32_t)hex64(fields[1]);
    uint64_t pc = hex64(fields[2]);
    uint64_t membase = hex64(fields[69]);
    const char *perms = fields[70];
    int np = (int)strlen(perms);
    uint64_t woff = hex64(fields[71]);
    const char *wh = fields[72];
    uint64_t tpidr_in = nf > 73 ? hex64(fields[73]) : 0;
    size_t wn = strlen(wh) / 2;
    size_t rlen = (size_t)np * PAGE;
    if (!place_code(pc, membase, rlen)) {
      printf("%s harness:badpc\n", fields[0]);
      fflush(stdout);
      continue;
    }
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
    *(uint64_t *)((uint8_t *)CTX + CTX_TPIDR) = tpidr_in;

    // The pad. slot = the last page of the code region, holding the test's x9.
    uint64_t slot = code_lo + 2 * PAGE;
    *(uint64_t *)slot = ctx[9];
    uint32_t *code = (uint32_t *)pc;
    // Store-exclusive (STXR/STLXR: size:001000:0:0:0:Rs:o0:Rt2:Rn:Rt; STXP/STLXP: 1:sz:001000:0:0:1:...):
    // arm the monitor with a load-exclusive of the same size at the same address when that load
    // cannot fault. Rt of the arming load is XZR; LDXP's Rt2 is x9, which the pad reloads after it.
    // Pad: [arm, ldr x9] if Rn != 9; [ldr x9, arm] for LDXR with Rn = 9; [ldr x9, arm, ldr x9]
    // for LDXP with Rn = 9.
    uint32_t arm = 0;
    int arm_first = 1, reload = 0;
    {
      int rn = (w >> 5) & 31;
      uint64_t base = rn == 31 ? ctx[31] : ctx[rn];
      if ((w & 0x3fe00000u) == 0x08000000u) {          // STXR/STLXR{B,H}
        uint64_t n = 1ull << (w >> 30);
        if ((base & (n - 1)) == 0 && readable(base, n, membase, perms, np)) {
          arm = 0x085f7c00u | (w & 0xc0000000u) | ((uint32_t)rn << 5) | 31;   // LDXR{B,H} zr, [Xn]
          arm_first = rn != 9;
        }
      } else if ((w & 0xbfe00000u) == 0x88200000u) {  // STXP/STLXP
        uint64_t n = (w >> 30) & 1 ? 16 : 8;
        if ((base & (n - 1)) == 0 && readable(base, n, membase, perms, np)) {
          arm = 0x887f0000u | (w & 0x40000000u) | (9u << 10) | ((uint32_t)rn << 5) | 31;  // LDXP zr, x9, [Xn]
          arm_first = rn != 9;
          reload = rn == 9;
        }
      }
    }
    uint64_t pad = pc - 4;
    uint32_t *slotldr, *armw = 0, *slotldr2 = 0;
    if (arm && reload) {
      pad = pc - 12;
      slotldr = code - 3; armw = code - 2; slotldr2 = code - 1;
      *W(armw) = arm;
    } else if (arm) {
      pad = pc - 8;
      if (arm_first) { armw = code - 2; slotldr = code - 1; }
      else { slotldr = code - 2; armw = code - 1; }
      *W(armw) = arm;
    } else {
      slotldr = code - 1;
    }
    for (uint32_t *ld = slotldr; ld; ld = (ld == slotldr ? slotldr2 : 0)) {
      int64_t off = (int64_t)(slot - (uint64_t)ld);
      *W(ld) = 0x58000009u | ((uint32_t)((off >> 2) & 0x7ffff) << 5);   // LDR x9, slot
    }
    *W(code) = w;
    // Clean the data written through the alias and invalidate the instruction cache, by the
    // executable addresses. The code pages stay read-only and executable: a store that reaches them
    // faults instead of changing the pad or the word.
    __builtin___clear_cache((char *)code_lo, (char *)(code_lo + 2 * PAGE));
    *(uint64_t *)((uint8_t *)CTX + CTX_PAD) = pad;

    g_sig = 0;
    g_landed = 0;
    g_padfault = 0;
    g_testpc = pc;
    g_padlo = pad;
    struct itimerval it = { { 0, 0 }, { 0, 200000 } }, off_it = { { 0, 0 }, { 0, 0 } };
    setitimer(ITIMER_VIRTUAL, &it, 0);
    int r = entry();
    setitimer(ITIMER_VIRTUAL, &off_it, 0);
    char status[96];
    uint64_t opc, tp = 0;
    if (r == 0 && g_landed) {
      snprintf(status, sizeof status, "ok");
      opc = g_pc;
      tp = g_tpidr;
    } else if (r == 0) {
      snprintf(status, sizeof status, "harness:nolanding");
      opc = 0;
    } else if (g_padfault) {
      snprintf(status, sizeof status, "harness:%s:%d:%llx", g_padfault == 2 ? "trampfault" : "padfault", g_sig,
               (unsigned long long)g_addr);
      opc = g_pc;
    } else {
      snprintf(status, sizeof status, "sig:%d:%llx", g_sig, (unsigned long long)g_addr);
      opc = g_pc;
      tp = tpidr_in;
    }
    printf("%s %s %016llx", fields[0], status, (unsigned long long)opc);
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
      for (uint64_t k = 0; k < PAGE; k++) {
        size_t o = (size_t)(i * PAGE + k);
        if (pg[k] != init_mem[o]) {
          printf("%s%04zx:%02x", any ? "," : "", o, pg[k]);
          any = 1;
        }
      }
    }
    if (!any) putchar('-');
    printf(" %016llx\n", (unsigned long long)tp);
    fflush(stdout);
    munmap((void *)membase, rlen);
  }
  return 0;
}
