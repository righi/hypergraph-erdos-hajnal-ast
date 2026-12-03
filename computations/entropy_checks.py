#!/usr/bin/env python3
"""Exhaustive small-instance tests of Lemma 3.2 (Mubayi's inequality),
Proposition 3.3 (entropy form) and Lemma 4.1 (entropy split).

Notation as in Section 2: X is uniform on V_1^s x ... x V_k^s (|V_i| = N),
x_a = (x_{1,a_1}, ..., x_{k,a_k}) for a in [s]^k, J(X) = {a : x_a in T},
rho(J) = Pr[J subset of J(X)], rho_full = rho([s]^k), p = |T|/N^k.

Tested (every instance listed is enumerated exhaustively):
  Lemma 3.2 and Proposition 3.3, for every nonempty T subset of V_1 x...x V_k:
      (k,N,s) in {(2,2,1),(2,2,2),(2,2,3),(2,3,1),(2,3,2),(3,2,1),(3,2,2)}
      Lemma 3.2:  rho(J) <= rho_full^{|J|/s^k} for every J subset of [s]^k
      Prop. 3.3:  log2 rho_full >= -H(J(X))/p
  Lemma 4.1, for every k-partite (k-1)-graph P with Sigma(P) nonempty and
  every nonempty G subset of Sigma(P):
      (k,N,s) in {(2,2,1),(2,2,2),(2,2,3),(2,3,1),(2,3,2),(3,2,1),(3,2,2)}
      H(J(X)) <= k s^{k-1} + sigma' s^k h(eta'),  with T = G.
Probabilities are exact rationals; entropies are floats, and each inequality
is checked with tolerance 1e-9; the minimum slack is reported.

Usage: python3 computations/entropy_checks.py
"""
from fractions import Fraction
from itertools import product, combinations
from math import log2

TOL = 1e-9
INSTANCES = [(2, 2, 1), (2, 2, 2), (2, 2, 3), (2, 3, 1), (2, 3, 2), (3, 2, 1), (3, 2, 2)]


def h(x):
    x = float(x)
    return 0.0 if x in (0.0, 1.0) else -x * log2(x) - (1 - x) * log2(1 - x)


def entropy(counts, total):
    return -sum(c / total * log2(c / total) for c in counts if c)


def jdist(k, N, s, T):
    """Distribution of J(X) as a dict bitmask -> count (over N^{ks} outcomes)."""
    idx = list(product(range(s), repeat=k))
    dist = {}
    for flat in product(range(N), repeat=k * s):
        lists = [flat[i * s:(i + 1) * s] for i in range(k)]
        mask = 0
        for bit, a in enumerate(idx):
            if tuple(lists[i][a[i]] for i in range(k)) in T:
                mask |= 1 << bit
        dist[mask] = dist.get(mask, 0) + 1
    return dist, len(idx)


def check_mubayi_entropy(k, N, s):
    cells = list(product(range(N), repeat=k))
    worst_mub, worst_prop, count = float("inf"), float("inf"), 0
    for r in range(1, len(cells) + 1):
        for Tt in combinations(cells, r):
            T = set(Tt)
            dist, m = jdist(k, N, s, T)
            total = N ** (k * s)
            full = (1 << m) - 1
            rho_full = Fraction(dist.get(full, 0), total)
            assert rho_full > 0  # Fact 2.1
            # rho(J) = sum over supersets: superset-sum transform
            sup = [0] * (1 << m)
            for mask, c in dist.items():
                sup[mask] += c
            for bit in range(m):
                for mask in range(1 << m):
                    if not mask >> bit & 1:
                        sup[mask] += sup[mask | 1 << bit]
            lr = log2(rho_full)
            for J in range(1 << m):
                if sup[J]:
                    slack = bin(J).count("1") / m * lr - log2(sup[J] / total)
                    worst_mub = min(worst_mub, slack)
                    assert slack >= -TOL, ("Lemma 3.2", k, N, s, T, J)
            p = len(T) / N ** k
            H = entropy(dist.values(), total)
            slack = lr + H / p
            worst_prop = min(worst_prop, slack)
            assert slack >= -TOL, ("Prop 3.3", k, N, s, T)
            count += 1
    return count, worst_mub, worst_prop


def polyads(k, N):
    """All k-partite (k-1)-graphs on parts {(i, v)}: (k-1)-sets as tuples
    (missing class i, values on the other classes)."""
    faces = [(i, vals) for i in range(k) for vals in product(range(N), repeat=k - 1)]
    for bits in range(1 << len(faces)):
        yield {faces[j] for j in range(len(faces)) if bits >> j & 1}


def simplices(k, N, P):
    out = []
    for v in product(range(N), repeat=k):
        if all((i, v[:i] + v[i + 1:]) in P for i in range(k)):
            out.append(v)
    return out


def check_split(k, N, s):
    worst, count = float("inf"), 0
    for P in polyads(k, N):
        Sig = simplices(k, N, P)
        if not Sig:
            continue
        sigma = Fraction(len(Sig), N ** k)
        for r in range(1, len(Sig) + 1):
            for Gt in combinations(Sig, r):
                G = set(Gt)
                eta = 1 - Fraction(len(G), len(Sig))
                dist, m = jdist(k, N, s, G)
                H = entropy(dist.values(), N ** (k * s))
                bound = k * s ** (k - 1) + float(sigma) * s ** k * h(eta)
                worst = min(worst, bound - H)
                assert bound - H >= -TOL, ("Lemma 4.1", k, N, s, P, G)
                count += 1
    return count, worst


def main():
    for (k, N, s) in INSTANCES:
        c, wm, wp = check_mubayi_entropy(k, N, s)
        print(f"Lemma 3.2 / Prop 3.3  (k,N,s)=({k},{N},{s}): {c:4d} sets T;"
              f" min slack {wm:.4f} / {wp:.4f}  OK")
    for (k, N, s) in INSTANCES:
        c, w = check_split(k, N, s)
        print(f"Lemma 4.1             (k,N,s)=({k},{N},{s}): {c:6d} pairs (P,G);"
              f" min slack {w:.4f}  OK")
    print("ALL CHECKS PASSED")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
