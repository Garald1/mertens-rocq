#!/usr/bin/env python3
"""Generate the block files of one directory from blocks/list.txt and blocks/sums.raw.
Usage: gen_blocks.py blocks1e11|blocks1e12. Refuses unless every block up to the last one of that
directory has a sum, and checks the known values of M first."""
import sys
KNOWN = {10**10: -33722, 10**11: -87856, 10**12: 62366, 7725038629: 43947, 7766842813: 50286}
target = sys.argv[1]
blocks = [l.split() for l in open('blocks/list.txt')]
sums = {}
for l in open('blocks/sums.raw'):
    name, a, b, s = l.split()
    sums[name] = (int(a), int(b), int(s))
M = 0
rows = []
for name, a, b, B, d in blocks:
    a, b, B = int(a), int(b), int(B)
    if name not in sums:
        if d == target: sys.exit(f"missing sum for {name}")
        break
    assert sums[name][:2] == (a, b)
    m0 = M; M += sums[name][2]
    if b in KNOWN:
        if KNOWN[b] != M: sys.exit(f"M({b}) = {M}, expected {KNOWN[b]}")
        print(f"M({b}) = {M} ok")
    rows.append((name, a, b, B, d, m0, M))
done = {r[2] for r in rows}
for k in KNOWN:
    if (target == 'blocks1e11' and k <= 10**11 or target == 'blocks1e12') and k not in done:
        sys.exit(f"M({k}) not reached")
n = 0
for name, a, b, B, d, m0, m1 in rows:
    if d != target: continue
    open(f"{d}/{name}.v", "w").write(
        "From Stdlib Require Import ZArith Uint63.\n"
        "From Mertens Require Import Kernel.\n"
        "Open Scope uint63_scope.\n\n"
        f"Lemma {name} : check {B} {a} {b} ({m0})%Z ({m1})%Z = true.\n"
        "Proof. vm_cast_no_check (eq_refl true). Qed.\n")
    n += 1
print(f"{n} files in {target}")
