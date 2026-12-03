#!/usr/bin/env python3
"""Reproduce Table 1 (tab:kst, Section 5.1): Theorem 1 versus
Kovari-Sos-Turan for k = 2 at L = log2 N = 10^5.

t_ours: the largest integer t >= 2 with g(t) >= 0, where (Section 5.1)
    g(t) = L - log2(e t) - 1/t - (4 + 4 t h(eta)) / (1 - eta),
which is inequality (1.1) of Theorem 1 for k = 2, sigma' = 1, divided by t.
g is strictly decreasing for t >= 2, so {t >= 2 : g(t) >= 0} is an interval
and t_ours is found by bisection.

t_KST: the largest integer t with (t-1) C(N,t) < N C((1-eta)N, t), N = 2^L.
Taking log2, the condition is
    log2(t-1) + sum_{i<t} log2((N-i)/((1-eta)N-i)) < L.
Each summand equals log2(1/(1-eta)) + delta_i with
0 < delta_i < log2(e) * i*eta/((1-eta)((1-eta)N - i)), so for the t ~ 10^8
relevant here the total correction is below 10^16 * 2^-99990, far below the
smallest margin ever encountered (the script asserts the margin is > 1e-9).
Hence t_KST is the largest t with log2(t-1) + t log2(1/(1-eta)) < L,
computed with 50-digit decimal arithmetic.

Columns: ratio = t_ours/t_KST; exact limit = (1-eta) log2(1/(1-eta)) / (4 h(eta));
eta->0 asymptotic = 1/(4 ln(e/eta)).

Usage: python3 computations/kst_table.py
"""
from decimal import Decimal, getcontext

getcontext().prec = 50
L = Decimal(10) ** 5
LN2 = Decimal(2).ln()
E = Decimal(1).exp()


def log2(x):
    return Decimal(x).ln() / LN2


def h(x):
    x = Decimal(x)
    return -x * log2(x) - (1 - x) * log2(1 - x)


def g(t, eta):
    t = Decimal(t)
    return L - log2(E * t) - 1 / t - (4 + 4 * t * h(eta)) / (1 - eta)


def largest_true(pred, lo):
    """Largest integer t >= lo with pred(t), pred monotone (True then False)."""
    assert pred(lo)
    hi = lo
    while pred(hi):
        hi *= 2
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if pred(mid):
            lo = mid
        else:
            hi = mid
    return lo


def t_ours(eta):
    t = largest_true(lambda t: g(t, eta) >= 0, 2)
    assert g(t, eta) >= 0 > g(t + 1, eta)
    return t


def kst_lhs(t, eta):
    return log2(t - 1) + t * log2(1 / (1 - eta))


def t_kst(eta):
    t = largest_true(lambda t: kst_lhs(t, eta) < L, 2)
    # the neglected correction is < 2^-99000; make sure it cannot matter
    assert L - kst_lhs(t, eta) > Decimal("1e-9")
    assert kst_lhs(t + 1, eta) - L > Decimal("1e-9")
    return t


PRINTED = {  # eta: (t_ours, t_KST, ratio, exact limit, asymptotic)
    "0.25": (23106, 240899, "0.0959", "0.0959", "0.1048"),
    "0.1": (47964, 657754, "0.0729", "0.0729", "0.0757"),
    "0.01": (306265, 6895189, "0.0444", "0.0444", "0.0446"),
    "0.001": (2188719, 69262010, "0.0316", "0.0316", "0.0316"),
}


def main():
    ok = True
    print("eta     t_ours    t_KST      ratio   exact_limit  asymptotic | printed")
    for es, printed in PRINTED.items():
        eta = Decimal(es)
        to, tk = t_ours(eta), t_kst(eta)
        ratio = Decimal(to) / Decimal(tk)
        lim = (1 - eta) * log2(1 / (1 - eta)) / (4 * h(eta))
        asym = 1 / (4 * (E / eta).ln())
        row = (to, tk, f"{ratio:.4f}", f"{lim:.4f}", f"{asym:.4f}")
        match = row == printed
        ok &= match
        print(f"{es:6s} {to:8d} {tk:10d}   {row[2]}  {row[3]}       {row[4]}"
              f"     | {printed}  {'OK' if match else 'MISMATCH'}")
    print("ALL MATCH" if ok else "SOME MISMATCH")
    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
