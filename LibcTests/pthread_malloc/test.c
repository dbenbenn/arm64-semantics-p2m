/* Checks the concrete claims of Def_Libc_Malloc and Def_Libc_Pthread against a real C library.
   Build: zig cc -target <triple> -O0 -fno-builtin test.c -o t && ./t   (one line per check, exit 1 on failure).
   -O0 -fno-builtin: at -O1 clang moves `errno = 0` across malloc (LLVM treats malloc as touching only
   memory the program cannot see), so the errno checks would test the compiler, not the library. */
#include <errno.h>
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static int fails;
#define CHECK(c, msg) do { int ok_ = (c); printf("%s %s\n", ok_ ? "ok  " : "FAIL", msg); if (!ok_) fails++; } while (0)

static int runs;
static volatile size_t huge = SIZE_MAX - 4096, half = SIZE_MAX / 2, three = 3;
static void init(void) { runs++; }
static pthread_once_t once = PTHREAD_ONCE_INIT;
static pthread_mutex_t zmutex; /* zero bytes, as in .bss */

int main(void) {
  /* malloc: huge request fails with ENOMEM; success is 16-aligned; malloc(0) null or freeable. */
  errno = 0;
  void *p = malloc(huge);
  int e1 = errno;
  printf("     malloc(huge) = %p, errno %d\n", p, e1);
  errno = e1;
  CHECK(p == NULL && errno == ENOMEM, "malloc(SIZE_MAX-4096) = NULL, errno ENOMEM");
  for (size_t n = 1; n < 300; n += 7) {
    void *q = malloc(n);
    if (!q || ((uintptr_t)q % 16) != 0) { CHECK(0, "malloc(n) 16-aligned"); break; }
    free(q);
  }
  CHECK(1, "malloc(1..300) 16-aligned");
  void *z = malloc(0);
  free(z);
  CHECK(1, "malloc(0) result passed to free");
  /* calloc: overflowing product fails with ENOMEM; success zeroed. */
  errno = 0;
  void *c = calloc(half, three);
  int e2 = errno;
  printf("     calloc overflow = %p, errno %d\n", c, e2);
  errno = e2;
  CHECK(c == NULL && errno == ENOMEM, "calloc overflow = NULL, errno ENOMEM");
  unsigned char *cz = calloc(37, 3);
  int allz = cz != NULL;
  for (int i = 0; cz && i < 111; i++) allz &= cz[i] == 0;
  CHECK(allz && ((uintptr_t)cz % 16) == 0, "calloc(37,3) zeroed and 16-aligned");
  /* free(NULL) and free keep errno. */
  errno = 1234;
  free(NULL);
  free(cz);
  CHECK(errno == 1234, "free does not change errno");
  /* __errno_location is stable. */
  CHECK(&errno == &errno && __errno_location() == &errno, "__errno_location() = &errno");
  /* pthread_once: PTHREAD_ONCE_INIT is int 0; init runs once; returns 0. */
  CHECK(sizeof once == 4 && *(int *)&once == 0, "PTHREAD_ONCE_INIT is the int 0");
  int r1 = pthread_once(&once, init), r2 = pthread_once(&once, init);
  CHECK(r1 == 0 && r2 == 0 && runs == 1, "pthread_once runs init once, returns 0");
  /* keys: new key has NULL value; set/get round trip. */
  pthread_key_t k;
  CHECK(pthread_key_create(&k, NULL) == 0, "pthread_key_create returns 0");
  CHECK(pthread_getspecific(k) == NULL, "new key's value is NULL");
  CHECK(pthread_setspecific(k, &k) == 0 && pthread_getspecific(k) == &k, "setspecific/getspecific");
  /* mutex: zero bytes are PTHREAD_MUTEX_INITIALIZER; lock/unlock return 0. */
  pthread_mutex_t init_m = PTHREAD_MUTEX_INITIALIZER;
  unsigned char zero[sizeof(pthread_mutex_t)] = {0};
  CHECK(memcmp(&init_m, zero, sizeof zero) == 0, "PTHREAD_MUTEX_INITIALIZER is all zero bytes");
  CHECK(pthread_mutex_lock(&zmutex) == 0 && pthread_mutex_unlock(&zmutex) == 0, "zero mutex locks/unlocks");
  printf("sizeof(pthread_mutex_t) = %zu; %d failures\n", sizeof(pthread_mutex_t), fails);
  return fails != 0;
}
