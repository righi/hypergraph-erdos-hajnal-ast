#!/usr/bin/env python3
"""Exact comparison, for r = 3, of the exponent savings c in log R_{3,F}(t) <= t^{2-c}.

* Conlon-Fox-Sudakov (JCTB 102 (2012), Theorem 3.1, p.1150): every induced-H-free 3-graph on n vertices
  contains, in it or its complement, K^(3)(s,s,s) with s = (log n)^{1/2 + delta}, delta = 1/(55 f^2),
  f = |V(H)|.  Rewritten as log R_{3,F}(s) <= s^{1/(1/2+delta)} = s^{2-c} this is
      c_CFS = 4 delta / (1 + 2 delta) = 4 / (55 f^2 + 2).
* Theorem D, part (D-v1), r = 3:  c_1 = (r-1)/(4M(r-1)+1) = 2/(8M+1),  M = C(f,3).
* Corollary D' (from part (D-v2)), r = 3: every c < 1/(M+1).

The script prints, with exact rational arithmetic, the set of f >= 3 for which c_1 > c_CFS and the
set for which 1/(M+1) > c_CFS, and checks that both are initial intervals of f >= 3 (with a proof
of the boundary via the sign of an explicit polynomial).  The case f = 3 is trivial (R_{3,F}(t) < 3t:
F is a single edge or empty, so an induced-F-free H is empty or complete), so the meaningful ranges
are 4 <= f <= 23 and 4 <= f <= 85.  The delta of Conlon-Fox-Sudakov is stated explicitly in their
Theorem 3.1 (JCTB p.1150); their logarithms are natural, which does not affect exponents.  It only compares the explicit exponents as
stated; it makes no claim about the best exponent obtainable by either method.
Usage: python3 -B computations/r3_exponent_comparison.py     (exit status 0 iff all checks pass)
"""
from fractions import Fraction as Fr
from math import comb
import sys

def c_cfs(f): return Fr(4, 55 * f * f + 2)
def c_v1(f): return Fr(2, 8 * comb(f, 3) + 1)
def c_v2(f): return Fr(1, comb(f, 3) + 1)

ok = True
FMAX = 2000
s1 = [f for f in range(3, FMAX) if c_v1(f) > c_cfs(f)]
s2 = [f for f in range(3, FMAX) if c_v2(f) > c_cfs(f)]
print("f with 2/(8C(f,3)+1) > 4/(55f^2+2):", f"{s1[0]}..{s1[-1]}", "contiguous:", s1 == list(range(s1[0], s1[-1] + 1)))
print("f with 1/(C(f,3)+1)  > 4/(55f^2+2):", f"{s2[0]}..{s2[-1]}", "contiguous:", s2 == list(range(s2[0], s2[-1] + 1)))
ok &= s1 == list(range(3, 24)) and s2 == list(range(3, 86))
# Boundary proofs.  For f >= 3:
#  c_v1 > c_CFS  <=>  110 f^2 > 32 C(f,3)  <=>  8f^2 - 189 f + 16 < 0   (divide by 16f/3 > 0)
#  c_v2 > c_CFS  <=>  55 f^2 - 2 > 4 C(f,3) <=>  2f^3 - 171 f^2 + 4f + 6 < 0   (times 3)
p1 = lambda f: 8 * f * f - 189 * f + 16
p2 = lambda f: 2 * f**3 - 171 * f * f + 4 * f + 6
for f in range(3, FMAX):
    ok &= ((c_v1(f) > c_cfs(f)) == (p1(f) < 0)) and ((c_v2(f) > c_cfs(f)) == (p2(f) < 0))
# p1 is a convex quadratic with p1(23) < 0 < p1(24); p2 is increasing for f >= 57 (p2' = 6f^2-342f+4 > 0)
ok &= p1(23) < 0 < p1(24) and p2(85) < 0 < p2(86) and all(6 * f * f - 342 * f + 4 > 0 for f in range(57, 58))
print("endpoint values: p1(23) =", p1(23), " p1(24) =", p1(24), " p2(85) =", p2(85), " p2(86) =", p2(86))
print("\n  f   c_CFS = 4/(55f^2+2)   c_v1 = 2/(8M+1)   1/(M+1)   c_v1/c_CFS")
for f in [3, 4, 5, 6, 10, 15, 20, 22, 23, 24, 25, 30, 50, 85, 86]:
    print(f"{f:4d}   {float(c_cfs(f)):.4e}          {float(c_v1(f)):.4e}        {float(c_v2(f)):.4e}   {float(c_v1(f)/c_cfs(f)):.4f}")
print("\nmeaningful ranges (f = 3 is trivial): c_v1 > c_CFS for 4 <= f <= 23; 1/(M+1) > c_CFS for 4 <= f <= 85")
print("\nALL OK" if ok else "\nFAILED")
sys.exit(0 if ok else 1)
