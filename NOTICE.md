# NOTICE (newest first)

- 2026-12-01 23:55 — **`mertens-lean.zip` is not on this laptop** (searched every directory and every
  zip from November on: no `MertensVMFast.v`, `block_sums.c`, `Mertens/Sieve.lean`). Not blocking:
  the C helper, the Rocq kernel and the correctness proof are written from scratch, following the
  handover's description (packed entries `2P + s`, pattern modulo 180180, kill on `p²`). The
  prototype's timings (261 / 320 ns per integer) cannot be compared against directly.
