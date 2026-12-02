#!/usr/bin/env python3
"""Block list: [1,1e11] in 1e9-blocks, cut also at 7725038629 and 7766842813; (1e11,1e12] in 2e9-blocks.
Prints: name a b B dir"""
from math import isqrt
cuts = sorted(set(list(range(10**9, 10**11 + 1, 10**9)) + [7725038629, 7766842813]))
ends = cuts + list(range(10**11 + 2 * 10**9, 10**12 + 1, 2 * 10**9))
a = 1
for i, b in enumerate(ends):
    d = "blocks1e11" if b <= 10**11 else "blocks1e12"
    print(f"b{i:04d} {a} {b} {isqrt(b)} {d}")
    a = b + 1
