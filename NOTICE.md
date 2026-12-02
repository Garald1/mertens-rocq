# NOTICE (newest first)

- 2026-12-02 12:07 — **M2 reached: the certificate for X = 10^11 compiles.** theories/Final1e11.v proves
  mertens_0571_1e11, mertens_sharp_1e11, mertens_half_1e11 and M(7725038629) = 43947,
  M(7766842813) = 50286, M(10^10) = −33722, M(10^11) = −87856. Print Assumptions: primitive ints/arrays
  and their spec axioms, plus Reals' classical axioms only. Tag cert-1e11; archive
  ~/Documents/lean/MertensRocq-cert-1e11.tar.gz. blocks1e12 still compiling (lid closed 09:06–10:52 = suspend).

- 2026-12-02 08:07 — M1 reached: all 102 blocks of blocks1e11 compiled without errors (3:06:15 wall, 65026 s user CPU). Tag blocks-1e11. blocks1e12 (450 blocks) started 08:06.

- 2026-12-01 23:55 — **`mertens-lean.zip` is not on this laptop** (searched every directory and every
  zip from November on: no `MertensVMFast.v`, `block_sums.c`, `Mertens/Sieve.lean`). Not blocking:
  the C helper, the Rocq kernel and the correctness proof are written from scratch, following the
  handover's description (packed entries `2P + s`, pattern modulo 180180, kill on `p²`). The
  prototype's timings (261 / 320 ns per integer) cannot be compared against directly.
