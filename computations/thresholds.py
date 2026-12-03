#!/usr/bin/env python3
"""Reproduce Table 2 (tab:thresh, Section 8 "Size of the thresholds").

For each (r, f) in the table, with M = C(f, r), a = 1/(2M(r-1)),
gamma = 1/(4M(r-1)^2), b = 1/(r-1) + gamma, c = (r-1)/(4M(r-1)+1),
and lambda = log2 log2 n (so L = log2 n = 2^lambda), the proof of Theorem D
requires, with eta = L^{-a}, sigma = eta^M (2f)^{-f}/4 and t = floor(L^b):

  (i)   n >= max(2f, r^2), eta <= 1/2 and 2 <= t <= sqrt(n)/e;
  (D1)  2^{r+4} L^{b(r-1)} eta log2(e/eta) <= L;
  (D2)  r 2^{r+3} L^{b(r-2)} / sigma <= L.

All three conditions are evaluated exactly in the log2 domain (L itself is far
too large for floating point): with lam = log2 L,
  log2 eta = -a lam,   log2(e/eta) = log2 e + a lam,
  log2(1/sigma) = a M lam + f log2(2f) + 2.
The script reports the least integer lambda at which (i), (D1), (D2) all hold,
the binding condition (the one that fails at lambda-1), and b*lambda, which is
log2 t_0 up to the floor in t = floor(L^b).  It also checks that all
conditions hold at lambda + 1, lambda + 10, ..., lambda + 10^4 and, for each
condition, that once it holds it keeps holding up to lambda + 10^4 (each
condition is of the form "positive power of L dominates a polylog").

Usage: python3 computations/thresholds.py
"""
from fractions import Fraction
from math import comb, log2, e, floor

LOG2E = log2(e)

TABLE = [(3, 3), (3, 4), (4, 4), (4, 5), (4, 6), (5, 5)]

# Values as printed in the manuscript:
# (r,f): (M, c printed, least lambda, binding, log t0 printed)
PRINTED = {
    (3, 3): (1, "0.222", 94, "D1", 52),
    (3, 4): (4, "0.061", 373, "D1", 192),
    (4, 4): (1, "0.231", 207, "D2", 74),
    (4, 5): (5, "0.049", 766, "D1", 259),
    (4, 6): (15, "0.0166", 2296, "D1", 769),
    (5, 5): (1, "0.235", 371, "D2", 98),
}


def params(r, f):
    M = comb(f, r)
    a = Fraction(1, 2 * M * (r - 1))
    gamma = Fraction(1, 4 * M * (r - 1) ** 2)
    b = Fraction(1, r - 1) + gamma
    c = Fraction(r - 1, 4 * M * (r - 1) + 1)
    assert 1 / b == (r - 1) - c  # 1/b = r-1-c (proof of Theorem D)
    return M, a, b, c


def cond_i(r, f, lam, a, b):
    # n = 2^L with L = 2^lam >= 2: n >= max(2f, r^2) iff L >= log2 max(2f,r^2)
    if lam < log2(log2(max(2 * f, r * r))):
        return False
    if a * lam < 1:          # eta = L^{-a} <= 1/2  iff  a*lam >= 1
        return False
    if b * lam < 1:          # t = floor(L^b) >= 2  iff  L^b >= 2
        return False
    # t <= sqrt(n)/e  iff  log2 t <= L/2 - log2 e; log2 t <= b*lam.
    # Here L = 2^lam is astronomically larger than b*lam once lam >= 4.
    if lam < 64:
        L = 2.0 ** lam
        t = floor(L ** float(b))
        return log2(t) <= L / 2 - LOG2E
    return True


def cond_D1(r, f, lam, a, b):
    a, b = float(a), float(b)
    lhs = (r + 4) + b * (r - 1) * lam - a * lam + log2(LOG2E + a * lam)
    return lhs <= lam


def cond_D2(r, f, lam, a, b, M):
    # (D2) <=> lam * (1 - b(r-2) - aM) >= log2 r + (r+3) + 2 + f log2(2f).
    # The coefficient of lam is computed exactly (Fraction); the constant is
    # an integer whenever r and 2f are powers of 2 (e.g. (r,f) = (4,4), where
    # equality holds at lambda = 207), so the comparison is then exact.
    coeff = 1 - b * (r - 2) - a * M
    const = log2(r) + (r + 3) + 2 + f * log2(2 * f)
    return float(coeff * lam) >= const if coeff * lam != const else True


def all_conds(r, f, lam, M, a, b):
    return (cond_i(r, f, lam, a, b), cond_D1(r, f, lam, a, b),
            cond_D2(r, f, lam, a, b, M))


def least_lambda(r, f):
    M, a, b, c = params(r, f)
    lam = 1
    while not all(all_conds(r, f, lam, M, a, b)):
        lam += 1
    prev = all_conds(r, f, lam - 1, M, a, b)
    binding = [name for name, ok in zip(("i", "D1", "D2"), prev) if not ok]
    # validity at lam + 1, lam + 10, ..., lam + 10^4, and monotonicity
    for d in (1, 10, 100, 1000, 10000):
        assert all(all_conds(r, f, lam + d, M, a, b)), (r, f, lam + d)
    for x in range(lam, lam + 10001):
        assert all(all_conds(r, f, x, M, a, b)), (r, f, x)
    return M, c, lam, binding, b


def main():
    print("(r,f)   M   c        least_lambda  binding  b*lambda   | printed")
    ok = True
    for (r, f) in TABLE:
        M, c, lam, binding, b = least_lambda(r, f)
        bl = float(b) * lam
        pM, pc, plam, pbind, plt = PRINTED[(r, f)]
        match = (M == pM and lam == plam and binding == [pbind]
                 and abs(float(c) - float(pc)) < 0.5 * 10 ** -(len(pc) - 2)
                 and plt == floor(bl))
        ok &= match
        print(f"({r},{f})  {M:2d}  {float(c):.4f}   {lam:6d}        {'/'.join(binding):5s}"
              f"  {bl:9.3f}  | M={pM} c={pc} lambda={plam} ({pbind}) log t0={plt}"
              f"  {'OK' if match else 'MISMATCH'}")
    # closed form for (4,4): (D2) reads L^{1/9} >= 2^{23}, so lambda = 207
    M, a, b, c = params(4, 4)
    exponent = 1 - (b * 2 + a * M)
    const = 2 + 7 + 2 + 4 * 3          # log2(r) + (r+3) + 2 + f log2(2f)
    assert exponent == Fraction(1, 9) and const == 23 and const / exponent == 207
    print("(4,4) closed form: (D2) <=> L^(1/9) >= 2^23, lambda = 207: OK")
    print("log t0 column = floor(b*lambda) (log2 t0 = log2 floor(L^b) <= b*lambda).")
    print("ALL MATCH" if ok else "SOME MISMATCH")
    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
