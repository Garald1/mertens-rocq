# Bounds on the Mertens function up to 10^12, checked in Rocq

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24818481.svg)](https://doi.org/10.5281/zenodo.24818481)

Version 1.0.1 (README corrections): DOI [10.5281/zenodo.24825652](https://doi.org/10.5281/zenodo.24825652). Version 1.0: [10.5281/zenodo.24818482](https://doi.org/10.5281/zenodo.24818482). All versions: [10.5281/zenodo.24818481](https://doi.org/10.5281/zenodo.24818481).

A Rocq development proving, for M(x) = Σ_{n ≤ x} μ(n):

- |M(x)| ≤ 0.571 √x for real 33 ≤ x ≤ 10^12, and |M(x)|/√x ≤ 50286/√7766842813 on the same range;
- |M(x)| ≤ √x/2 for real 201 ≤ x < 7725038629;
- M(7725038629) = 43947, M(7766842813) = 50286, M(10^10) = −33722, M(10^11) = −87856, M(10^12) = 62366.

The code and proofs were written by an AI assistant (Claude) and have not been reviewed by a human.
The Rocq kernel, with its bytecode VM, checks every proof.

- [`README-1e12.md`](README-1e12.md): the statements to read, what is trusted (and the level of rigour), versions, how to rebuild.
- [`README-1e12-math.md`](README-1e12-math.md): the algorithm, where each idea comes from, optimizations not used, running times.
- `README-1e11.md`, `README-1e11-math.md`: the same for the earlier certificate up to 10^11 (tag `cert-1e11`).

The compiled `.vo` files are not in the repository; the release archive `MertensRocq-cert-1e12.tar.gz` contains them.

Licence: Apache-2.0 (see `LICENSE`).
