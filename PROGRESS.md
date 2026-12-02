# PROGRESS — Mertens bounds in Rocq

Read this first when resuming. Newest state at the top of each section.

## Decisions (made without Harald, who was asleep)

- `mertens-lean.zip` missing: everything written from scratch (see NOTICE.md).
- Laptop has 12 threads / 31 GB, shared with a Lean build (zeta-cert-main, Count10000, 2 processes of
  ~4.5 GB) and its Comparator run afterwards. Budget per the handover: 8 threads, 10 GB.
- No sudo: opam 2.3.0 binary in `~/.local/bin`, switch `rocq` (OCaml 5.3.0), repos default +
  rocq-released. Log: `~/Documents/lean/.rocq-install.log`.

## Done

- 2 Dec 08:07 — **M1**: all 102 blocks of blocks1e11 compiled, 0 errors (3:06:15 wall, 65026 s user,
  200 s sys, max RSS 1.25 GB). Tag `blocks-1e11` (annotated, on 4d3ce65: the .vo files are not tracked).
- C sums done: 1:34:29 wall, 27704 s user; all five known M values match.
- Proof files compiling: Loop, Arr, Mu, Sieve, Ent, Segment (pattern part: pattern_get, pat_entry_ok).
  Lesson: lia with a big-array hypothesis in context hangs (cost a 4 h stalled compile); prove
  arithmetic first, then rewrite.

- **M0 (2 Dec 00:40)**: `theories/Kernel.v` frozen (read-only, tag `kernel-frozen`, sha256 1a22565f…).
  Rocq 9.3.0 (OCaml 5.3.0), rocq-stdlib 9.2.0, mathcomp 2.6.0, in opam switch `rocq`:
  `export PATH=$HOME/.local/bin:$PATH; eval $(opam env --switch=rocq)`.
  Tests (`tests/Cmp.v`, expectations `tests/Cmp.expect`): agrees with `cref/block_sums` on all ranges
  of the handover's list; wrong `m1`, violated bounds (shifted `m0`), `B < 13`, `b >= (B+1)^2` give false.
  Kernel speed on this laptop (i7-1365U: 2 P-cores + 8 E-cores, 12 threads; loaded): about 0.8 µs per
  integer near 10^11–10^12, i.e. 3–4× the prototype's figure. Expect ~3 h for [1,1e11] and ~30 h for
  (1e11,1e12] at -j 7 (not the 12–15 h of the handover). Tuning done: lazy boolean tests (andb/orb are
  strict in the VM), loop leaves unrolled ×4, growing chunks, per-segment threshold for the bounds.
- C helper `cref/block_sums.c` (from scratch; byte log sums, carried offsets): ~21 ns/integer.
  Block list `blocks/list.txt` (552 blocks; `scripts/blocks.py`). Sums: `scripts/run_sums.sh` →
  `blocks/sums.raw`. Checked: M(7725038629)=43947, M(7766842813)=50286, M(1e10)=-33722, M(1e11)=-87856.
- Deviation: the 1e11 block files were generated once the sums up to 1e11 were in and checked, before
  M(1e12) was available (the 1e12 files are generated only after M(1e12) = 62366 is checked;
  `scripts/gen_blocks.py` refuses otherwise).

## Running

- `scripts/run_blocks.sh blocks1e12` (nohup, started 2 Dec 08:06), log `logs/blocks1e12.log`;
  450 blocks of 2e9, expected about 30 h at -j 7. Resume: rerun the same command.
- Unrelated to this project: the Lean Comparator in ~/Documents/lean/zeta-cert-main (1 process, ~2 GB).

## Next

1. When the sums finish: `python3 scripts/gen_blocks.py blocks1e12` (checks M(1e12)), add the files to
   `_CoqProject`, `rocq makefile -f _CoqProject -o Makefile.coq`, and after blocks1e11 is done
   `nohup scripts/run_blocks.sh blocks1e12 > logs/blocks1e12.log 2>&1 &` (M1 first: tag blocks-1e11).
2. The proof (plan below).

## Proof plan (Step 4), file by file

- `Loop.v`: `iter d f j w stop x` = `fold_left (fun x i => f i x)` over `j, j+step, …` below `stop`,
  when `w = step·2^d`, `j + w` has no overflow (< 2^62) and `j + step·2^d >= stop` (enough depth).
  Array corollary: a loop of `a.[i <- h a.[i]]` over distinct indices changes exactly those entries.
- `Mu.v` (mathcomp): `mu`, `M`; `mu n = 0` if `p² | n`; `mu n = (-1)^ω(n)` if squarefree; for
  `1 <= n < (B+1)²` with no `p² | n` (p prime ≤ B): `n = P·r` with `r = 1` or a prime `> B`.
- `Primes.v`: `primes5 B` = (count, array) of exactly the primes in `[5, B]`, increasing
  (Eratosthenes, `composites B`.[i] = 0 ⇔ i prime, for 2 ≤ i ≤ B).
- `Pattern.v`: `pattern.[j]` = the entry of any `n ≡ j (mod W)` after the primes 2..13 (4 | n or 9 | n → 0).
- `Segment.v`: after `segment np ps s`, entry `j < L` of `n = s + j` is in `{0,1}` if `p² | n` for a prime
  `p ≤ B`, else `2·P + parity` (P = product of primes `p ≤ B` dividing n). Invariant over the primes
  processed so far; killed entries stay in `{0,1}` under `upd`.
- `Check.v`: `step_M` adds `mu n`; `sharp_ok`/`vs_ok` ⇔ the bounds (lia, ZifyUint63);
  `check_spec : check B a b m0 m1 = true -> M (a-1) = m0 -> M b = m1 /\ bounds on [a,b]`.
- `Chain.v`, `Final1e11.v` (generated), `Real.v`.
