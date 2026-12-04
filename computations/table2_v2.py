#!/usr/bin/env python3
"""Reproduce Table 2 (tab:thresh) of the manuscript.

Columns
  (r,f), M, c, least lambda, binding condition, floor(b*lambda)
      -- part (D-v1) of Theorem D; computed by thresholds.py (in this directory),
         function least_lambda.
  t0_v2  -- part (D-v2): least integer t >= 2 with t*log2(t) >= 2^(M+1)
         (compare.py, function v2_threshold; resolved exactly).
  log2 t* -- crossover: t* = least integer t >= 2 at which the (D-v2) bound
         K t^(r-1-1/(M+1)) (log2 t)^(M/(M+1)) is smaller than the (D-v1) bound
         (t+1)^(r-1-c); (D-v2) is weaker for 2 <= t < t* and stronger for t >= t*
         (compare.py, function crossover; resolved as an exact integer).

The script prints the regenerated values next to the values printed in the
manuscript and exits with status 0 only if all agree.

Usage (from the directory containing computations/):
    python3 -B computations/table2_v2.py
Standard library only.  Running time: a few seconds.
"""
import os
import sys

sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)

import thresholds            # computations/thresholds.py
import compare               # computations/compare.py
from decimal import localcontext

TABLE = thresholds.TABLE     # [(3,3), (3,4), (4,4), (4,5), (4,6), (5,5)]

# Values printed in the manuscript: (t0_v2, log2 t* to 2 decimals)
PRINTED_V2 = {
    (3, 3): (3, "73.59"),
    (3, 4): (10, "198.66"),
    (4, 4): (3, "97.70"),
    (4, 5): (16, "293.13"),
    (4, 6): (5298, "908.49"),
    (5, 5): (3, "122.40"),
}


def main():
    ok = True
    print("(r,f)  M  c       lambda bind floor(b*lam) | t0_v2  log2 t*      | printed")
    for (r, f) in TABLE:
        M, c, lam, binding, b = thresholds.least_lambda(r, f)
        pM, pc, plam, pbind, plt = thresholds.PRINTED[(r, f)]
        blam = (b * lam).numerator // (b * lam).denominator
        v1ok = (M == pM and lam == plam and binding == [pbind] and blam == plt)
        p = compare.params(r, f)
        v2 = compare.v2_threshold(p)
        cx = compare.crossover(p)
        with localcontext() as ctx:
            ctx.prec = compare.BASE_PREC
            u = float(cx["u"])
        t0p, up = PRINTED_V2[(r, f)]
        v2ok = (v2["t0"] == t0p and f"{u:.2f}" == up)
        # sanity: the crossover lies above the (D-v1) threshold for these pairs
        band = cx["t"] > compare.v1_threshold(p)["t0"]
        ok &= v1ok and v2ok and band
        print(f"({r},{f}) {M:2d}  {float(c):.4f}  {lam:5d}  {'/'.join(binding):4s} {blam:6d}"
              f"       | {v2['t0']:5d}  {u:10.4f}  | lambda={plam} {pbind} {plt}; t0_v2={t0p} log2 t*={up}"
              f"  {'OK' if (v1ok and v2ok) else 'MISMATCH'}"
              f"{'' if band else '  (no weaker band!)'}")
    print("ALL MATCH" if ok else "SOME MISMATCH")
    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
