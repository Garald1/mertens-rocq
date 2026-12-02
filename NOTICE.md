# NOTICE (newest first)

- 2026-12-02 08:07 — M1 reached: all 102 blocks of blocks1e11 compiled without errors (3:06:15 wall, 65026 s user CPU). Tag blocks-1e11. blocks1e12 (450 blocks) started 08:06.

- 2026-12-01 23:55 — **`mertens-lean.zip` is not on this laptop** (searched every directory and every
  zip from November on: no `MertensVMFast.v`, `block_sums.c`, `Mertens/Sieve.lean`). Not blocking:
  the C helper, the Rocq kernel and the correctness proof are written from scratch, following the
  handover's description (packed entries `2P + s`, pattern modulo 180180, kill on `p²`). The
  prototype's timings (261 / 320 ns per integer) cannot be compared against directly.
