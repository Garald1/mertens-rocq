/* block_sums a b B : print "a b S" with S = sum_{a <= n <= b} mu(n).
   Segmented sieve with the primes p <= B only; requires b < (B+1)^2, so that after removing the
   primes <= B from a squarefree n, what is left is 1 or a prime (> B).
   Written from scratch (the handover's cref/block_sums.c was not available). Only produces
   candidate block sums: every value used is re-checked exactly by the Rocq kernel.

   Per n: sign (killed by p^2 | n, flipped by p | n) and lg = sum over p | n, p <= B, of
   round(4 log2 p) (a byte). If n is squarefree, n = P q with P the product of those primes and q = 1
   or a prime > B; 4 log2 q > 4 log2 B >= 4 log2 3. The rounding error of lg is at most 0.5 per prime
   (at most 12 primes), so q = 1 iff 4 log2 n - lg < 4 log2 B / 2 + 6 (checked: B >= 2^8 makes the
   gap large; smaller B use exact products). Next multiples are carried across segments. */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>

#define SEG (1u << 19)

static int64_t exact(uint64_t a, uint64_t b, uint64_t B) {   /* small cases: exact products */
  int64_t S = 0;
  for (uint64_t n = a; n <= b; n++) {
    uint64_t m = n; int s = 1, sq = 0;
    for (uint64_t p = 2; p <= B && p * p <= n * 1 && m > 1; p++) {
      if (m % p == 0) { m /= p; s = -s; if (m % p == 0) { sq = 1; break; } }
    }
    if (sq) continue;
    if (m > 1) s = -s;
    S += s;
  }
  return S;
}

int main(int argc, char **argv) {
  if (argc != 4) { fprintf(stderr, "usage: block_sums a b B\n"); return 2; }
  uint64_t a = strtoull(argv[1], 0, 10), b = strtoull(argv[2], 0, 10), B = strtoull(argv[3], 0, 10);
  if (a < 1 || a > b || (B + 1) * (B + 1) <= b) { fprintf(stderr, "bad arguments\n"); return 2; }
  if (B < 256) { printf("%llu %llu %lld\n", (unsigned long long)a, (unsigned long long)b,
                        (long long)exact(a, b, B)); return 0; }
  char *comp = calloc(B + 1, 1);
  uint32_t *pr = malloc(sizeof(uint32_t) * (B / 2 + 10)); size_t np = 0;
  for (uint64_t i = 2; i <= B; i++) {
    if (comp[i]) continue;
    pr[np++] = (uint32_t)i;
    for (uint64_t j = i * i; j <= B; j += i) comp[j] = 1;
  }
  free(comp);
  uint8_t *lgp = malloc(np);
  uint64_t *nx = malloc(8 * np), *nq = malloc(8 * np);
  for (size_t k = 0; k < np; k++) {
    uint64_t p = pr[k];
    lgp[k] = (uint8_t)lround(4.0 * log2((double)p));
    nx[k] = (a + p - 1) / p * p;
    nq[k] = (a + p * p - 1) / (p * p) * (p * p);
  }
  uint8_t *lg = malloc(SEG); int8_t *sg = malloc(SEG);
  double half = 2.0 * log2((double)B);   /* 4 log2 B / 2 */
  int64_t S = 0;
  for (uint64_t lo = a; lo <= b; lo += SEG) {
    uint64_t hi = lo + SEG - 1; if (hi > b) hi = b;
    uint64_t len = hi - lo + 1;
    memset(lg, 0, len); memset(sg, 1, len);
    for (size_t k = 0; k < np; k++) {
      uint64_t p = pr[k]; uint8_t l = lgp[k];
      uint64_t m = nx[k];
      for (; m <= hi; m += p) { lg[m - lo] += l; sg[m - lo] = -sg[m - lo]; }
      nx[k] = m;
      uint64_t q = p * p, t = nq[k];
      for (; t <= hi; t += q) sg[t - lo] = 0;
      nq[k] = t;
    }
    /* threshold per segment: 4 log2 n varies by < 0.01 within a segment for lo > 2^27 */
    for (uint64_t i = 0; i < len; i++) {
      int s = sg[i];
      if (s == 0) continue;
      double ln4 = 4.0 * log2((double)(lo + i));
      S += (ln4 - lg[i] < half + 6.0) ? s : -s;
    }
  }
  printf("%llu %llu %lld\n", (unsigned long long)a, (unsigned long long)b, (long long)S);
  return 0;
}
