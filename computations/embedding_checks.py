#!/usr/bin/env python3
"""Small-instance tests of the proof of Lemma 6.1 (counting embedding lemma).

The implication of Lemma 6.1 itself cannot be tested at small sizes (if
eps*n^k < 1, a polyad with a single simplex is admissible; see Section 10 and
small_claims.py).  Following the proof, this script tests, on random hosts H
and random k-graphs F (fixed seed, so the run is deterministic):

  (alpha)  for every step j and every w, the fibre Y(w) equals the simplex
           set of the polyad P(w) constructed in the proof (with
           i(l) = min(e \\ e_l));
  (count)  |Z_{j+1}| = sum_w |{y in Y(w) : y(e) in A_e}|, and, whenever every
           big fibre (|Y(w)| >= eps n^k) satisfies the density inequality,
           |Z_{j+1}| >= rho(|Z_j| - eps n^f)  (the Claim);
  (cert)   contrapositive certificate extraction: whenever Z_M is empty (in
           particular for every induced-F-free host, which is also checked
           directly by brute force), some step j and some big w give a polyad
           P(w) on (U_i : i in e) with at least eps n^k simplices, fewer than
           a rho-fraction of which lie in A_e; i.e. an explicit witness that
           A_e is not k-(eps, rho)-dense.  The proof guarantees one exists.

Here eps = rho^M (2f)^{-f}/4 exactly (Fraction), U_1, ..., U_f are consecutive
blocks of size m = floor(n/f), and A_e = H if e in E(F), complement otherwise.

Usage: python3 computations/embedding_checks.py
"""
import random
from fractions import Fraction
from itertools import combinations, permutations, product
from math import comb

CONFIGS = [  # (k, f, n, number of random (F, H) pairs)
    (2, 3, 6, 400), (2, 3, 9, 300), (2, 4, 8, 300),
    (3, 3, 6, 300), (3, 4, 8, 200), (3, 4, 9, 100),
]
RHOS = [Fraction(1, 2), Fraction(1, 3), Fraction(1, 4)]


def induced_free(H, F, k, f, n):
    Fs = set(map(frozenset, F))
    for img in permutations(range(n), f):
        if all((frozenset(img[i] for i in e) in H) == (e in Fs)
               for e in map(frozenset, combinations(range(f), k))):
            return False
    return True


def run_one(k, f, n, F, H, rho, stats):
    M = comb(f, k)
    eps = rho ** M / Fraction((2 * f) ** f) / 4
    m = n // f
    U = [list(range(i * m, (i + 1) * m)) for i in range(f)]
    edges = [tuple(e) for e in combinations(range(f), k)]   # e_1, ..., e_M
    Fset = set(map(frozenset, F))

    def in_A(e, x):
        s = frozenset(x[i] for i in e)
        return (s in H) == (frozenset(e) in Fset)

    Z = set(product(*U))
    found_cert = False
    for j in range(M):
        e = edges[j]
        R = [i for i in range(f) if i not in e]
        prev = edges[:j]
        fibres = {}
        for x in Z:
            fibres.setdefault(tuple(x[i] for i in R), []).append(tuple(x[i] for i in e))
        new_size, all_dense = 0, True
        for w in product(*(U[i] for i in R)):
            Y = set(fibres.get(w, []))

            def full(y):
                x = [None] * f
                for pos, i in enumerate(e):
                    x[i] = y[pos]
                for pos, i in enumerate(R):
                    x[i] = w[pos]
                return x
            # (alpha): build P(w) as in the proof
            il = [min(set(e) - set(el)) for el in prev]
            P = {}
            for i in e:
                others = [i2 for i2 in e if i2 != i]
                Pi = set()
                for yp in product(*(U[i2] for i2 in others)):
                    # complete yp to a full y arbitrarily on coordinate i:
                    # conditions with i(l) = i do not depend on y_i
                    y = []
                    it = iter(yp)
                    for i2 in e:
                        y.append(U[i][0] if i2 == i else next(it))
                    x = full(y)
                    if all(in_A(el, x) for el, ii in zip(prev, il) if ii == i):
                        Pi.add(yp)
                P[i] = Pi
            Sigma = set()
            for y in product(*(U[i] for i in e)):
                if all(tuple(y[p2] for p2, i2 in enumerate(e) if i2 != i) in P[i] for i in e):
                    Sigma.add(y)
            assert Sigma == Y, "(alpha) fails"
            stats["alpha"] += 1
            good = sum(1 for y in Y if in_A(e, full(y)))
            new_size += good
            if len(Y) >= eps * n ** k and len(Y) > 0:
                if good < rho * len(Y):
                    all_dense = False
                    found_cert = True
        Znew = {x for x in Z if in_A(e, x)}
        assert len(Znew) == new_size, "(count) identity fails"
        if all_dense:
            assert len(Znew) >= rho * (len(Z) - eps * n ** f), "(count) Claim fails"
            stats["claim"] += 1
        Z = Znew
    if not Z:
        assert found_cert, "(cert) no certificate although Z_M is empty"
        stats["cert"] += 1
    return Z


def main():
    rng = random.Random(20261202)
    stats = {"alpha": 0, "claim": 0, "cert": 0, "free_hosts": 0, "runs": 0}
    for (k, f, n, trials) in CONFIGS:
        for _ in range(trials):
            allk_f = list(combinations(range(f), k))
            F = [e for e in allk_f if rng.random() < 0.5]
            q = rng.choice([0.1, 0.3, 0.5, 0.7, 0.9])
            H = {frozenset(s) for s in combinations(range(n), k) if rng.random() < q}
            free = induced_free(H, F, k, f, n)
            for rho in RHOS:
                Z = run_one(k, f, n, F, H, rho, stats)
                stats["runs"] += 1
                if free:
                    assert not Z, "induced-F-free host but Z_M nonempty"
            stats["free_hosts"] += free
        print(f"(k,f,n)=({k},{f},{n}): {trials} random (F,H) pairs x {len(RHOS)} values of rho  OK")
    print(f"fibres checked for (alpha): {stats['alpha']}; Claim instances: {stats['claim']};"
          f" certificates extracted (Z_M empty): {stats['cert']};"
          f" induced-F-free hosts: {stats['free_hosts']}; runs: {stats['runs']}")
    print("ALL CHECKS PASSED")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
