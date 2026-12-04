#!/usr/bin/env python3
"""Numerical claims about Theorem D (D-v2) and Proposition 7.3 (limit of the parameter
optimisation) in the manuscript.

(a) The constant c_F of Proposition 7.3 and the ratio K/c_F printed in Remark 7.4,
    for (r,f) = (2,2), (4,4), (4,5).
(b) A grid check (log domain) that min over rho in (0,1/2] of
        g(rho) = A' t^(r-2) rho^(-M) + B' t^(r-1) h(rho)
    is at least c_F * T(t), T(t) = t^(r-1-1/(M+1)) (log2 t)^(M/(M+1)),
    for r = 2..6, f = r..r+3, t in {2, 3, 10, 10^3, 10^6, 10^12}.
(c) The first admissible t (t log2 t >= 2^(M+1)) for M = 1..15.

Usage: python3 -B computations/barrier_constants.py      (standard library only)
"""
from math import comb, log2, log, e, sqrt

PRINTED_RATIO = {(2, 2): "528", (4, 4): "2.7e5", (4, 5): "2.6e7"}
PRINTED_FIRST_T = [3, 4, 7, 10, 16, 27, 47, 81, 144, 256, 463, 843, 1547, 2855, 5298]


def consts(r, f):
    M = comb(f, r)
    A = r * 2 ** (r + 1) * (2 * f) ** f
    B = 2 ** r
    C = A ** (1 / (M + 1)) * B ** (M / (M + 1))
    m = M / (M + 1)
    cF = min(C * (2 * (M + 1)) ** (-m), 2 ** (r + 1) * (e * log(2) / (2 * M)) ** m)
    K = r * 2 ** (r + 5) * (2 * f) ** f
    return M, A, B, cF, K


def h(x):
    return -x * log2(x) - (1 - x) * log2(1 - x) if 0 < x < 1 else 0.0


def main():
    ok = True
    for (r, f), want in PRINTED_RATIO.items():
        M, A, B, cF, K = consts(r, f)
        ratio = K / cF
        got = f"{ratio:.0f}" if ratio < 1e4 else f"{ratio:.1e}".replace("e+0", "e")
        match = got == want
        ok &= match
        print(f"({r},{f}) M={M} c_F={cF:.4f} K={K} K/c_F={ratio:.4g} printed {want} {'OK' if match else 'MISMATCH'}")
    worst = float("inf")
    for r in range(2, 7):
        for f in range(r, r + 4):
            M, A, B, cF, K = consts(r, f)
            for t in (2, 3, 10, 10 ** 3, 10 ** 6, 10 ** 12):
                T = t ** (r - 1 - 1 / (M + 1)) * log2(t) ** (M / (M + 1))
                best = float("inf")
                # rho = 2^-y, y = 1, 1.01, 1.02, ... (stops once the first term alone exceeds the minimum)
                for i in range(0, 40001):
                    y = 1 + i * 0.01
                    rho = 2.0 ** (-y)
                    if M * y > 1000:
                        break
                    t1 = A * t ** (r - 2) * 2.0 ** (M * y)
                    if t1 > best:      # first term increases in y: no smaller value beyond
                        break
                    g = t1 + B * t ** (r - 1) * h(rho)
                    best = min(best, g)
                worst = min(worst, best / (cF * T))
    print(f"grid: min_rho g / (c_F T) over the grid = {worst:.4f} (must be >= 1)")
    ok &= worst >= 1
    first = []
    for M in range(1, 16):
        t = 2
        while t * log2(t) < 2 ** (M + 1):
            t += 1
        first.append(t)
    print(f"first admissible t, M=1..15: {first} {'OK' if first == PRINTED_FIRST_T else 'MISMATCH'}")
    ok &= first == PRINTED_FIRST_T
    print("ALL OK" if ok else "SOME MISMATCH")
    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
