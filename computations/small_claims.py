#!/usr/bin/env python3
"""Reproduce the isolated numerical claims in the main paper.

(a) Section 10 ("Formal verification", subsection "Supplementary computations"): at rho = 1/2 the least n with
    eps * n^k >= 1 is 60 for (k, f) = (4, 5), where
    eps = eps(F, rho) = rho^M (2f)^{-f} / 4 and M = C(f, k)  (Lemma 6.1).
(b) Proposition 5.1 (ii): 96 * 2^{-20/3} * delta^{1/3} * (ln n)^{2/3} <= (1/2) log2 n
    for all delta in (0,1] once ln n >= 2.248.  The exact threshold is
    (192 ln 2 * 2^{-20/3})^3 = 2.2477...
(c) Remark 6.2 (1): C(f,3) < 3 f^2 exactly when f <= 20; and comparing
    eps_ours = rho^{C(f,3)} (2f)^{-f}/4 with eps_CFS = (2f)^{-10} rho^{3f^2},
    eps_ours > eps_CFS for every rho in (0,1/2] when 3 <= f <= 20, and
    eps_ours < eps_CFS for every rho in (0,1/2] when f >= 21 (checked here for
    21 <= f <= 200; for f >= 10 it is immediate since both factors are <= 1).
    The ratio eps_ours/eps_CFS = rho^{C(f,3)-3f^2} (2f)^{10-f}/4 is monotone in
    rho, so it suffices to compare at rho = 1/2 (and note the limit rho -> 0).
(d) Theorem D for r = 3: c = (r-1)/(4M(r-1)+1) = 2/(8M+1).

All arithmetic is exact (Fraction / integers) except (b), which uses floats
with a reported margin.

Usage: python3 computations/small_claims.py
"""
from fractions import Fraction
from math import comb, log


def claim_a():
    k, f, rho = 4, 5, Fraction(1, 2)
    M = comb(f, k)
    eps = rho ** M / Fraction((2 * f) ** f) / 4
    n = 1
    while eps * n ** k < 1:
        n += 1
    print(f"(a) (k,f)=(4,5), M={M}, eps=1/{1/eps}: least n with eps*n^4 >= 1 is {n}"
          f"  [printed: 60]  {'OK' if n == 60 else 'MISMATCH'}")
    return n == 60


def claim_b():
    thr = (192 * log(2) * 2 ** (-20 / 3)) ** 3
    ok = thr < 2.248
    # spot check of the inequality at delta = 1 slightly above the threshold
    x = 2.248
    lhs = 96 * 2 ** (-20 / 3) * x ** (2 / 3)
    rhs = 0.5 * x / log(2)
    ok &= lhs <= rhs
    print(f"(b) exact threshold for ln n: {thr:.6f} (< 2.248: {thr < 2.248});"
          f" at ln n = 2.248, delta = 1: lhs={lhs:.6f} <= rhs={rhs:.6f};"
          f" ln 10 = {log(10):.4f} > 2.248  {'OK' if ok and log(10) > 2.248 else 'MISMATCH'}")
    return ok


def claim_c():
    ok = True
    smaller = [f for f in range(3, 201) if comb(f, 3) < 3 * f * f]
    ok &= smaller == list(range(3, 21))
    half = Fraction(1, 2)
    for f in range(3, 201):
        C, Q = comb(f, 3), 3 * f * f
        # ratio(rho) = rho^(C-Q) * (2f)^(10-f) / 4
        r_half = half ** (C - Q) * Fraction(2 * f) ** (10 - f) / 4
        if f <= 20:
            # C - Q < 0: ratio decreasing in rho, minimum over (0,1/2] at 1/2
            ok &= C < Q and r_half > 1
        else:
            # C - Q > 0: ratio increasing in rho, maximum over (0,1/2] at 1/2
            ok &= C > Q and r_half < 1
    print(f"(c) C(f,3) < 3f^2 exactly for f in 3..20 (checked f <= 200);"
          f" Lemma 6.1 eps better for 3<=f<=20 and worse for 21<=f<=200 at every"
          f" rho in (0,1/2]  {'OK' if ok else 'MISMATCH'}")
    return ok


def claim_d():
    ok = all(Fraction(2, 4 * M * 2 + 1) == Fraction(2, 8 * M + 1) for M in range(1, 1000))
    print(f"(d) r=3: c = 2/(8M+1)  {'OK' if ok else 'MISMATCH'}")
    return ok


def main():
    ok = all([claim_a(), claim_b(), claim_c(), claim_d()])
    print("ALL MATCH" if ok else "SOME MISMATCH")
    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
