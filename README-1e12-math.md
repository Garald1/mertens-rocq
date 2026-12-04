# The algorithm, where each idea comes from, what was not used, and running times

This is a companion to `README-1e12.md`. It is `README-1e11-math.md` with the measured times for
(10^11, 10^12] in place of the projections (§6.3) and the line counts updated (§7).

It describes the computation in `theories/Kernel.v` and
in the C helper `cref/block_sums.c`, says where each idea comes from, and lists the optimizations
that were not used, and why.

## 1. Provenance of the code

The code was written by Claude (an AI assistant) on 1–2 December 2026, following a handover
written by Harald Helfgott. The handover described a Rocq prototype (`rocq/MertensVMFast.v`) and a
Lean proof (`Mertens/Sieve.lean`, `Fast.lean`, …) in a zip file, `mertens-lean.zip`. That zip was
not on the machine, so nothing was copied from it. Both the kernel and the proof were written from
scratch, following the handover's prose description.

Where this document says an idea comes from "the handover", that means the handover's text. It
does not mean code from the prototype. The sources cited for ideas are:

- **[H]** G. Hurst, *Computations of the Mertens function and improved bounds on the Mertens conjecture*, Math. Comp. 87 (2018).
  - §2: the sieve that keeps the signed product of the primes found. Hurst attributes it to Deléglise–Rivat (Experiment. Math. 5, 1996).
  - §2: the log-space variant with byte arrays, after Kuznetsov (arXiv:1108.0135). It adds log2 p | 1 (an odd number) per prime, so the low bit of the sum is the parity of the number of primes.
  - §5.1: pre-sieving small prime powers with a periodic pattern. This is folklore; Hurst is cited for the specific period.
  - §5.1: division by invariant integers via multiplication (Granlund–Montgomery). Avoiding division is folklore.
  - §7.1: bucketing primes by the next block they hit.
- **[HT]** H. A. Helfgott and L. Thompson, *Summing μ(n): a faster elementary algorithm*, Res. Number Theory 9 (2023), section "Implementation details", item 2.
  - It stores S = Σ_{p | n, p ≤ √x₀} ⌈log₄ p⌉ instead of the product of those primes. The product is less than the product of all primes dividing n if and only if S < ⌈log₄ n⌉: an exact integer criterion, with no rounding error.
  - It credits the idea to Kuznetsov, to [H], and to Helfgott's book *The ternary Goldbach problem*, §4.5.1.
- **[HO]** the handover (Harald Helfgott's design for this project).
- **[F]** folklore: standard techniques with no particular source.
- **[C]** choices made here, during implementation. None of them is new mathematics. They are engineering, for speed inside Rocq's VM.

## 2. Why a sieve over every n

The statements bound |M(x)| for every real x ≤ X, so M(n) is needed at every integer n ≤ X, not
only at a few points. This rules out the combinatorial algorithms that compute a single value
M(x) in time well below x: Lagarias–Odlyzko/Deléglise–Rivat style methods, Helfgott–Thompson's
elementary O(x^{3/5}(log log x)^{2/5}) method, or the combinatorial part of [H]. Those could give
M(10^12) as an independent check, but the sieve gives it anyway. The whole computation is
therefore a segmented sieve over [1, X] that computes μ(n) for every n, keeps a running M(n), and
tests both bounds at each n.

## 3. The kernel (`theories/Kernel.v`, run by the VM)

### 3.1 Blocks

- [HO] **Block layout.**
  - [1, 10^11] is cut into blocks of 10^9, with extra cuts at 7725038629 and 7766842813, so that these are block ends: 102 blocks in all.
  - (10^11, 10^12] is cut into blocks of 2·10^9: 450 blocks.
- [HO] **Sieving bound per block.** Each block [a, b] uses B = ⌊√b⌋, so that b < (B+1)². Low blocks are therefore cheaper.
- [HO] **The check function.**
  - Each block is one lemma `check B a b m0 m1 = true`, proved by `vm_cast_no_check (eq_refl true)`.
  - The kernel evaluates it once in the VM at `Qed`. `vm_compute; reflexivity` would evaluate it twice.
  - `check` tests its own preconditions: 13 ≤ B ≤ 2·10^6, 1 ≤ a ≤ b ≤ 10^13, b < (B+1)², |m0|, |m1| ≤ 2^39. So the correctness theorem needs no per-block side conditions.
- [HO] **Chaining.** The values m0 = M(a−1) and m1 = M(b) come from the C helper (§4). They are claims that `check` verifies. `Chain.v` composes the blocks.

### 3.2 Primes

- [F] **The primes up to B.** Inside each block they come from a plain sieve of Eratosthenes on an array of size B+1 (`composites`, `primes5`). This costs at most 0.1 s per block and is not worth optimizing.

### 3.3 Entries

- [H §2, first algorithm, after Deléglise–Rivat; encoding: HO] **Each entry stores a product, not a sum of logarithms.**
  - The entry for n is 2P + s, where P is the product of the primes p ≤ B found to divide n and s is the parity of their number.
  - Dividing by p updates 2P + s to 2(pP) + (1 − s).
  - "Killed" entries (p² | n) are 0 or 1. The update maps {0, 1} into {0, 1}, so the order of the updates does not matter once an entry is killed.
  - At the end, for 1 ≤ n < (B+1)², an entry 2P + s ≥ 2 gives μ(n) = (−1)^s if P = n and −(−1)^s otherwise, because n/P is then a prime > B. An entry < 2 gives μ(n) = 0.
  - **This is Hurst's first algorithm (§2) in a different encoding.** Hurst stores the signed integer m[n], multiplied by −p for each prime and set to 0 on p², so |m[n]| = P and sign(m[n]) = (−1)^(number of primes). The entry 2P + s holds the same information.
  - Keeping the parity in the low bit is also not new: Hurst's log-space variant does it, through log2 p | 1.
  - Hurst's signed version needs no "is it killed?" test either, since 0·(−p) = 0. Here, the update maps {0, 1} into {0, 1}.
  - What the encoding buys is specific to Rocq. Primitive integers (`Uint63`) are unsigned, so every entry stays a nonnegative integer below 2^63 (P ≤ n ≤ 10^13). The proof then reasons in `Z` with no wraparound and no signed interpretation.
  - Its cost: an update is a multiplication plus a few cheap operations (`land`, two subtractions, an addition), where the signed version is one multiplication. In two's complement, −p·e mod 2^63 is the same machine operation, so the signed version could be written with `Uint63` and read through `Sint63`.
  - Which one is faster in the VM was not measured. The handover's claim is that the array write dominates.
- [F; period 180180 from HO] **Pre-sieving with a periodic pattern.**
  - This is folklore. For comparison, Hurst (§5.1) pre-sieves 2, 3, 4, 5, 7, 9, 11, with period 13860.
  - Here the pattern has period W = 180180 = 4·9·5·7·11·13. It records the primes 2, 3, 5, 7, 11, 13 in the packed form, and kills 4 | n and 9 | n.
  - Squares p² with p ≥ 5 are killed in the main sieve, not in the pattern.
  - The pattern is computed once per block (`pattern`) and copied into each segment with the primitive `copy`.
  - The main loop then only handles primes 17 ≤ p ≤ B (multiply) and 5 ≤ p ≤ B (kill on p²).

### 3.4 Segments

- [HO, suggestion; C, choice of K] **Segment length.** L = K·W with K = 8, i.e. L = 1,441,440. The pattern is laid out over 8 periods.
  - A segment's cost has a part proportional to the number of primes (about 78,000 near 10^12: finding each prime's first multiple). Longer segments reduce how often that part is paid.
  - K = 8 was chosen without a measured comparison against other values. I had planned to time K = 23, the largest under `PArray.max_length`, but did not.
- [F] **First multiple.** The first multiple of q in a segment is found with one `mod` per prime per segment (`first s q`).

### 3.5 The bounds test

- [C] **A running offset.** M is kept as Mo = M(n) + 2^40 in a primitive 63-bit integer. The value Mo = 0 is a failure sentinel: once a bound fails, the whole run returns 0 and `check` returns false. This avoids signed arithmetic and option types in the hot loop.
- [C] **A cheap threshold per segment.**
  - At the start of each segment, the kernel computes T = thr(n0) for the segment's first n0.
  - T is a lower bound, over n ≥ n0, for the largest |M| allowed by both inequalities: the sharp one, 7766842813·M² ≤ 2528681796·n, and von Sterneck's, 4M² ≤ n, below 7725038629. It uses `sqrt` of primitive integers and a fixed-point constant C18 = ⌊2528681796·2^18/7766842813⌋.
  - For each n, the test is then two comparisons: |Mo − 2^40| ≤ T.
  - Only when that fails (rare: M near its extremes) does the slow path run. The slow path applies the fixed-point test and, if that is inconclusive, the exact test in `Z`.
  - The handover asked for "cheap test first, Z only in the rare exact case". The per-segment threshold is my addition.
- [C] **Every n is tested.** The bounds are not skipped between local extrema.

### 3.6 VM-level engineering

All of this is [C]. Each change kept was measured; see §6.1.

- [C] **No unary counters.** Loops are written with a combinator (`iter`/`grow`) that recurses on a small `nat` depth and halves a stride. It runs consecutive chunks of 4, 8, 16, … steps, so a loop of n steps costs O(n + log n), whatever its bound, and never builds a unary number.
- [C] **Leaf unrolling ×4** in `iter`.
- [C] **Nested `if`s instead of `andb`/`orb` in hot tests.** In the VM, `andb`/`orb` evaluate both arguments. In the first version, the bounds test was `(cheap test) || (exact test in Z)`, so the slow `Z` multiplication ran at every n. That was very likely most of the first version's slowness (§6.1).
- [C] **The update formula** p·(e − e%2) + (1 − e%2) uses `e land 1` for e%2, so there is no division per update.
- [C, tried and not kept] **A hand-specialised update loop** (no closure, unrolled). It was benchmarked against the generic `loop (upd p)`. Three runs each gave no consistent difference, so it was dropped.

## 4. The C helper (`cref/block_sums.c`, not trusted)

It computes the block sums ∑_{a ≤ n ≤ b} μ(n) that become m0, m1. It is never trusted: every value is
recomputed by the kernel.

- [H §2, log-space variant, modified; see also HT] **Byte logarithms.**
  - It stores per n a byte lg = ∑_{p | n, p ≤ B} round(4·log2 p) and a separate sign byte.
  - n is squarefree with no prime factor > B iff 4·log2 n − lg is small; the threshold is stated in the file's header.
  - For B < 256 it uses exact products instead.
  - This is close to Hurst's trick, but not his encoding. Hurst stores ⌊log2 p⌋|1 and keeps the sign in the low bit; here the sign is a separate array and the scale is 4·log2.
  - This was not proved. It did not need to be, since its output is checked.
- [F] **Carried offsets.** Each prime's next multiple and next multiple of p² are carried across segments, so there is no division per segment. Segments have 2^19 entries.
- **Not used in C:** pre-sieving, Hurst's division-free tricks and bucketing. At 21 ns per integer, the helper was not the bottleneck.

## 5. Optimizations not used, and why

| Optimization | Source | Why not used |
|---|---|---|
| Sum of logarithms instead of products in the kernel | [H §2], [HT] | Its two gains mostly disappear in the VM. (1) Space, hence cache: in C a byte per entry instead of 8 makes the array fit in cache, and that is most of the speed-up; Rocq's primitive arrays hold only 63-bit integers, so every entry takes 8 bytes either way. (2) Additions instead of multiplications: in the VM each operation costs an interpreter dispatch, much more than the arithmetic, so `add` and `mul` cost about the same, and an update is always read, one operation, write (the handover's estimate was that the array accesses dominate). The final test would cost the same (`P = n` against `S ≥ ⌈log₄ n⌉`; the primitive `head0` gives the bit length of n). Against this, the proof would need more work: with [HT]'s exact ⌈log₄ p⌉ criterion, a short inequality lemma (with some care in small cases) and the parity of the number of primes; with Hurst's rounded logarithms, his Theorem 2.1 about rounding errors. This is a cost argument: it was not measured. |
| Division by multiplication with precomputed constants (Granlund–Montgomery) | [F; used by H §5.1] | Division is used only once per prime per segment (`first`), and `mod` is a primitive in the VM. Nothing to gain. |
| Bucketing primes by the next segment they hit | [H §7.1] | B ≤ 10^6 < L = 1,441,440, so every prime p ≤ B has a multiple in every segment. There is nothing to skip. |
| 2-bit or byte storage of μ, small storage of M | [H §7.1] | Rocq's primitive arrays hold 63-bit integers; there are no byte arrays. μ is not stored at all: it is consumed as it is computed. |
| Pre-sieving more prime powers (25, 49, 17, …) into the pattern | [F] | The period would grow past the useful array size: W·17 = 3,063,060 per copy. Not tried. |
| Skipping n with 4 \| n or 9 \| n during the scan | [F] | Not tried. Their entries are already 0, so the cost is one array read and one comparison each. |
| Tuning K (segment length) | [HO] | K = 8 was not compared with other values (see §3.4). |
| Parallelism inside a block | [F] | The VM is single-threaded. Parallelism comes from compiling 7 block files at once (`make -j 7`). |
| Combinatorial algorithms for single values (Deléglise–Rivat, Helfgott–Thompson) | — | The bounds need every n (§2). |
| `native_compute` | — | Forbidden by the handover: it enlarges the trusted base (the OCaml compiler). |

## 6. Running times

Machine: a laptop with an Intel i7-1365U (2 performance and 8 efficiency cores, 12 threads); 8 vCPUs
and about 10 GB of RAM were available. The Rocq builds used `make -j 7`. A Lean build and a Lean
kernel check were running on the same machine throughout, so all times are on a loaded machine.

### 6.1 Kernel tuning

These are measurements of `run` by `vm_compute` on ranges of 10^7 integers.

| Version | Near 10^11 | Near 10^12 |
|---|---|---|
| First version (fixed-depth loops, `andb`/`orb` tests) | > 600 s (stopped) | — |
| Growing-chunk loops + lazy boolean tests | 10.4 s | 11.9 s |
| + leaf unrolling ×4 + per-segment threshold (frozen kernel) | 8.3 s | 9.1 s |

The cost of one segment of 1.44 M entries went from 1.44 s to 0.69 s with the loop rewrite. The handover's
figures for its prototype (261 ns per integer near 10^11, 320 ns near 10^12, on a 2-core cloud VM)
could not be compared directly, since the prototype was not available.

### 6.2 Measured: up to 10^11

| Step | Wall time | CPU time | Memory |
|---|---|---|---|
| C helper, all 552 block sums (up to 10^12), 7 parallel jobs | 1 h 34 min | 27,704 s (7.7 h) | 5 MB per job |
| 102 blocks of [1, 10^11], `make -j 7` | 3 h 06 min | 65,025 s (18.1 h) | ≤ 1.2 GB per job |
| Proof files (`theories/`, 13 files incl. `Final1e11.v`) | 126 s | 121 s | ≤ 0.8 GB |

- **Per block of 10^9 integers:** between 31 s (the first block, B = 31622) and 778 s; the mean is 637 s.
- **Kernel speed:** about 0.6–0.8 µs per integer, including the bounds tests. The C helper takes about 21 ns per integer.
- **The largest proof files:** `Segment.v` takes 43 s and `Check.v` 41 s.

### 6.3 Measured: (10^11, 10^12]

| Step | Wall time | CPU time | Memory |
|---|---|---|---|
| 450 blocks of (10^11, 10^12], `make -j 7` | 2 Dec 08:06 → 3 Dec 15:58, about 23 h awake | 558,511 s (155.1 h) | ≤ 1.28 GB per job |
| `Final1e12.v` (chain of all 552 blocks, the statements) | 7.7 s | 7.3 s | 0.76 GB |

- **Per block of 2·10^9 integers:** CPU time between 791 s (b0510) and 2,023 s (b0297); the mean is
  1,241 s. That is about 0.62 µs per integer. Other builds (Lean) ran on the machine during part of the
  run, so these times are on a loaded machine and their spread was not analysed further.
- **Wall time.** The 31 h 52 min between start and end include three suspends with the lid closed
  (2 Dec 09:06–10:52 and about 19:15–22:04; 3 Dec 01:21–05:02, about 8 h 15 min in all) and a
  power-off on low battery (3 Dec 07:57, restart 08:27). The 7 blocks in progress at the power-off
  were recompiled from the start; finished `.vo` files were kept (each one matched an entry in the log).
  About 23 h of awake time remain, as projected.
- **Compared with the projection:** 155 CPU-hours, as projected (≈ 450 × 1,240 s). `Final1e12.v`
  took 8 s rather than the projected minute.
- **On a dedicated machine with 8 free cores,** expect about 15–20 h wall time for (10^11, 10^12].
  That is still 1–1.5 times the handover's estimate of 12–15 h, since the kernel is about 2–3 times
  slower per integer than the prototype's figure.

## 7. The proof

| File | Lines | What it proves |
|---|---|---|
| `Loop.v` | 242 | the loop combinator equals a fold over j, j+step, … < stop |
| `Arr.v` | 102 | array lemmas |
| `Mu.v` | 140 | μ, M; for 1 ≤ n < (B+1)², μ(n) from the primes ≤ B dividing n |
| `Sieve.v` | 236 | `primes5` returns exactly the primes in [5, B] |
| `Ent.v`, `Segment.v`, `SegMain.v` | 88 + 134 + 262 | the invariant of the segment entries: 2P + s, or 0/1 if killed |
| `MuZ.v`, `Entry.v` | 187 + 145 | one scan step adds μ(n) |
| `Check.v` | 302 | `check = true` ⇒ M(b) = m1 and every n ∈ [a, b] satisfies both bounds |
| `Chain.v`, `Real.v` | 19 + 93 | chaining the blocks; from integers to real x |

The proof follows the structure the handover described for the Lean proof (`Sieve.lean`,
`Fast.lean`, `Chain.lean`, `Real.lean`), without access to it. `Kernel.v` (the computation) has 181 lines. The generated
`Final1e11.v` has 261 lines and `Final1e12.v` 1,211 (two lines per block). The total of `theories/` is
3,603 lines (2,392 without `Final1e12.v`).
