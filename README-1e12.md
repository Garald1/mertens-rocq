# Mertens function bounds up to 10^12, checked in Rocq

This archive contains a Rocq development that proves the following, where M(x) = Σ_{n ≤ x} μ(n):

- for real x with 33 ≤ x ≤ 10^12: |M(x)| ≤ 0.571 √x, and the sharp form |M(x)|/√x ≤ 50286/√7766842813;
- for real x with 201 ≤ x < 7725038629: |M(x)| ≤ √x/2;
- M(7725038629) = 43947, M(7766842813) = 50286, M(10^10) = −33722, M(10^11) = −87856 and M(10^12) = 62366.

It extends the 10^11 archive (`README-1e11.md`, also included): the same kernel and proofs, with 450
more block files for (10^11, 10^12]. `Final1e11.v` is still there and still compiles.

The code and proofs were written by an AI assistant (Claude) and have not been reviewed by a human.
The Rocq kernel checks every proof. The statements, though, need a human reader: see "What to read" below.

For the algorithm, where each idea comes from (Hurst, the handover, folklore, choices made here),
the optimizations not used and why, and the measured and projected running times, see
`README-1e12-math.md`.

## What to read (the statements)

You only need to read these definitions and statements. Everything else is checked by Rocq.

- `theories/Mu.v`, lines 11–18: `mu` and `M` on `nat`. `mu` is defined from mathcomp's `primes` and `logn`, independently of the computation. `M 0 = 0` and `M (k+1) = M k + mu (k+1)`.
- `theories/Check.v`: `Mz n := M (Z.to_nat n)`.
- `theories/Real.v`, line 7: `MR x := M (Z.to_nat (Int_part x))`, i.e. M at the floor of a real x.
- `theories/Final1e12.v`, from line 1170 to the end:
  - `M_7725038629`, `M_7766842813`, `M_10000000000`, `M_100000000000`, `M_1000000000000`, with their `MR_…` versions on the reals;
  - `mertens_0571_1e12`, `mertens_sharp_1e12`, `mertens_half_1e12`;
  - the `Print Assumptions` commands.

## What is trusted

- **The Rocq kernel and the bytecode VM.** The large computations are checked by the VM, through `vm_compute` and `vm_cast_no_check`. `native_compute` is not used anywhere.
- **Primitive integers and arrays** (`Uint63`, `PArray`) and their specification axioms. They appear in `Print Assumptions`.
- **The classical axioms of the standard library's Reals.** Only the statements on the reals use them.

There is no `Admitted`, and the development adds no `Axiom` or `Parameter` of its own. The full `Print Assumptions` output is in `audit/PrintAssumptions-1e12.txt`. It lists the same axioms as for 10^11.

The proofs have not yet been re-checked with `rocqchk`, Rocq's standalone checker for `.vo` files. An earlier
version of this README said that `rocqchk` does not use the VM. That was wrong: it does not by default, for
historical reasons, but the option `-bytecode-compiler yes` turns the VM on (thanks to Guillaume Melquiond for
the correction). Tests re-checked block `blocks1e11/b0000` in 246 s (610 s to compile) and block `blocks1e12/b0550` in 610 s (917 s to compile), with about 0.5 GB each. At that rate, re-checking everything takes about two thirds of the compile time: roughly 115 CPU-hours for 10^12, 12 CPU-hours for 10^11. See
"Re-checking with rocqchk" below.

## What is NOT trusted

Rocq re-checks everything these produce:

- `cref/block_sums.c`, the C program that computed M at the block boundaries (`blocks/sums.tsv`). These values are only claims: each block file recomputes μ on its range and checks them.
- The Python scripts in `scripts/`, which generate the block files and `Final1e11.v`, `Final1e12.v`.
- The `.vo` files included in the archive. Please rebuild from the sources rather than load them.

## Level of rigour

One has to trust something. Here is what, in more detail:

- **The VM.** For Rocq's developers, the VM is part of the kernel: a bug in the VM is a bug in the
  kernel. It is still more code than the kernel's conversion checker alone: `vm_compute` and
  `vm_cast_no_check` compile terms to bytecode and run them in an interpreter written in OCaml and C.
  The primitive integers and arrays are implemented in OCaml and C, outside the kernel's logic, and
  are specified by the axioms that `Print Assumptions` lists. The VM and the primitives have had
  soundness bugs in the past, which were fixed.
- **Re-checking.** `rocqchk -bytecode-compiler yes` can re-check every `.vo` file, VM computations
  included (see below); this has not been done yet for the whole development. It is a second checker
  from the same project, sharing the VM, not an independent kernel such as NanoDa, which re-checks
  what Lean's kernel checked.
- **The usual background:** the OCaml compiler that built Rocq, and the hardware, as for any
  machine-checked computation.
- **Where this stands:**
  - stronger than an unchecked computation, such as the C helper alone;
  - stronger than Lean's `native_decide`, which compiles the computation with Lean's whole compiler
    and trusts the result through an extra axiom (`Lean.ofReduceBool`). Here the VM is part of the
    kernel's conversion check, and adds no axiom;
  - weaker than a computation done by kernel reduction alone and re-checked by an independent
    kernel, such as Lean's `decide +kernel` replayed through NanoDa;
  - about the same as most large computational proofs in Rocq, which use `vm_compute` in the same way.

## Re-checking with rocqchk

`rocqchk` re-checks `.vo` files without trusting them, so the shipped `.vo` files can be used. They must
come from the same versions of Rocq and the libraries (see "Versions"); otherwise, rebuild first. To check
in parallel, run one `rocqchk -norec` per file (it checks that file and admits its dependencies, each of
which is checked by its own call):

```sh
cd MertensRocq
Q="-Q theories Mertens -Q blocks1e11 Mertens.B11 -Q blocks1e12 Mertens.B12"
{ for f in theories/*.v; do echo "Mertens.$(basename $f .v)"; done
  for f in blocks1e11/b*.v; do echo "Mertens.B11.$(basename $f .v)"; done
  for f in blocks1e12/b*.v; do echo "Mertens.B12.$(basename $f .v)"; done
} | xargs -P 12 -I{} sh -c "rocqchk -bytecode-compiler yes $Q -norec {} > chk-{}.log 2>&1 || echo FAILED {}"
grep -L 'Modules were successfully checked' chk-*.log   # prints nothing if everything passed
```

## Versions

- Rocq 9.3.0, compiled with OCaml 5.3.0
- rocq-stdlib 9.2.0
- rocq-mathcomp-boot 2.6.0

They are also listed in `audit/versions.txt`.

## How to rebuild

```sh
cd MertensRocq
find . -name '*.vo' -o -name '*.vos' -o -name '*.vok' -o -name '*.glob' | xargs rm -f   # optional: drop shipped .vo files
rocq makefile -f _CoqProject -o Makefile.coq
make -f Makefile.coq -j 7 TIMED=1
```

(`_CoqProject-1e11` builds only the 10^11 part.) Times on 8 vCPUs:

- the proof files in `theories/` up to `Real.v`: about 2 minutes;
- the 102 block files in `blocks1e11/`: about 3 h 06 min wall time and 18 CPU-hours with 7 jobs;
- the 450 block files in `blocks1e12/`: 155 CPU-hours, about 23 h wall time with 7 jobs on a loaded
  laptop (15–20 h expected on 8 free cores); at most 1.3 GB of RAM per job;
- `Final1e12.v`: about 8 s. Its `Print Assumptions` output appears in the build log.

Per-file times are in `audit/proof-times-1e11.txt` and `audit/block-times-1e12.txt` (block, wall s,
user s, KB). The wall times there include periods when the laptop was suspended; use the user times.

## How it works

- **The computational kernel** (`theories/Kernel.v`) is a segmented sieve written with primitive integers and arrays. It computes μ(n) for n up to 2^50 and keeps a running sum of M. For every n, it checks the two inequalities in `goodm` (`Check.v`) against M(n).
- **The proofs.** `Segment.v`, `SegMain.v`, `Entry.v` and `MuZ.v` prove that each sieve entry gives μ(n). `Check.v` proves that `check B a b m0 m1 = true` implies M(b) = m1 and that every n in [a, b] is good, given M(a−1) = m0.
- **The blocks.** Each `blocks1e11/bNNNN.v` (resp. `blocks1e12/bNNNN.v`) file evaluates `check` on one range of at most 10^9 (resp. 2·10^9) numbers, with `vm_cast_no_check (eq_refl true)`; the kernel then checks it in the VM at `Qed`.
- **The final file.** `Chain.v` chains the blocks together. `Real.v` passes from integers to real x.

## Integrity

`audit/SHA256SUMS-1e12.txt` lists the sha256 of the sources and `.vo` files as built for 10^12 (`audit/SHA256SUMS-1e11.txt`, for the 10^11 build, is kept). The archive itself has a `.sha256` file next to it.
