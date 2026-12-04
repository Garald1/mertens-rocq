# NOTICE (newest first)

- 2026-12-04 04:40 — **M4 reached: the certificate for X = 10^12 compiles.** theories/Final1e12.v proves
  mertens_0571_1e12 (|M(x)| ≤ 0.571 √x for 33 ≤ x ≤ 10^12), mertens_sharp_1e12
  (|M(x)|/√x ≤ 50286/√7766842813 on the same range), mertens_half_1e12 (|M(x)| ≤ √x/2 for
  201 ≤ x < 7725038629), and M(7725038629) = 43947, M(7766842813) = 50286, M(10^10) = −33722,
  M(10^11) = −87856, M(10^12) = 62366. Rocq 9.3.0 (OCaml 5.3.0), rocq-stdlib 9.2.0, mathcomp-boot 2.6.0.
  Print Assumptions: the same 46 axioms as for 10^11 (primitive Uint63/PArray specifications, Reals'
  classical axioms, functional extensionality); no Admitted, no axiom of our own, no native_compute
  (audit/PrintAssumptions-1e12.txt). Times: 450 blocks1e12 files, 155.1 CPU-hours (user), longest
  2024 s CPU (b0297), peak 1.28 GB per file; wall 2 Dec 08:06 → 3 Dec 15:58 with 7 jobs, including
  suspends and a power-off (restart 3 Dec 08:27; the restart alone took 27054 s); Final1e12.v 7.7 s,
  0.76 GB. Proof files in theories/: 3603 lines. Tags blocks-1e12, cert-1e12; archive
  ~/Documents/lean/MertensRocq-cert-1e12.tar.gz. Deviations: none from the handover; the block runner
  was restarted once after the power-off (all finished .vo files matched log entries).
- 2026-12-04 04:20 — **M3 reached: all 450 block files for 10^12 compile** (make exit 0 on 2026-12-03 at
  15:58; no errors). Tag blocks-1e12.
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
