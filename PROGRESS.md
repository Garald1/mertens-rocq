# PROGRESS — Mertens bounds in Rocq

Read this first when resuming. Newest state at the top of each section.

## Decisions (made without Harald, who was asleep)

- `mertens-lean.zip` missing: everything written from scratch (see NOTICE.md).
- Laptop has 12 threads / 31 GB, shared with a Lean build (zeta-cert-main, Count10000, 2 processes of
  ~4.5 GB) and its Comparator run afterwards. Budget per the handover: 8 threads, 10 GB.
- No sudo: opam 2.3.0 binary in `~/.local/bin`, switch `rocq` (OCaml 5.3.0), repos default +
  rocq-released. Log: `~/Documents/lean/.rocq-install.log`.

## Done

## Running

- Rocq + mathcomp install (opam).

## Next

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
