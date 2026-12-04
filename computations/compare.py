#!/usr/bin/env python3
"""Exact quantitative comparison of the two parts (D-v1) and (D-v2) of Theorem D.

Standard library only (fractions + decimal). Deterministic; precision pinned (BASE_PREC digits,
raised automatically to digits(t) + GUARD when an exact integer t has to be resolved).

  (D-v1) (paper Thm D + Sec. 7/8, computations/thresholds.py):
      log2 R < (t+1)^{1/b},  1/b = r-1-c,  c = (r-1)/(4M(r-1)+1),  M = C(f,r),
      b = 1/(r-1) + 1/(4M(r-1)^2),  a = 1/(2M(r-1)),  lam = log2 log2 n, L = 2^lam.
      Conditions (exactly as in the proof and in thresholds.py):
        (i)  L >= log2 max(2f,r^2),  a*lam >= 1,  b*lam >= 1,  b*lam <= L/2 - log2 e
        (D1) r+4 + log2(log2 e + a*lam) <= (a/2)*lam          [b(r-1)-a = 1-a/2]
        (D2) log2 r + r+5 + f*log2(2f) <= (1 - b(r-2) - aM)*lam
      lam* = least REAL lam from which all hold for every larger lam (D1 convex-minus-linear,
      D2 linear, (i) trivially monotone), n0 = ceil(2^(2^lam*)).
      The proof's consequence step needs n* = ceil(2^((t+1)^{1/b})) >= n0, i.e. (up to a
      coincidence of size 2^-n0) (t+1)^{1/b} >= 2^lam*, i.e. t+1 >= 2^(b*lam*).
      => t0_v1 = max(2, ceil(2^(b*lam*)) - 1), verified directly at t0_v1 and t0_v1 - 1.
  (D-v2) (paper Thm D + Sec. 7/8):
      log2 R < K t^{r-1-1/(M+1)} (log2 t)^{M/(M+1)},  K = r 2^{r+5} (2f)^f,
      for integer t >= 2 with t*log2 t >= 2^{M+1}.  t0_v2 = least such t.

  Crossover: Dlt(t) = log2 B1(t) - log2 B2(t)
            = beta1*log2(t+1) - log2 K - beta2*log2 t - m*log2 log2 t,   m = M/(M+1).
  As a function of u = log2 t this is beta1*softplus2(u) - linear - m*log2 u: CONVEX in u.
  Dlt(2) < 0 (checked), Dlt -> +inf, so {t >= 2 : v2 < v1} = [t*, inf) for a unique integer t*,
  and v2 >= v1 (v2 weaker or equal) for every 2 <= t < t*.

Usage:
  python3 compare.py                     # report
  python3 compare.py --exact             # also print the exact integers t0_v1, t0_v2, t*
  python3 compare.py --check-thresholds  # also cross-check least integer lambda against
                                         # computations/thresholds.py for all 25 grid pairs
                                         # (imported read-only, no bytecode written)
"""
import os
import sys
from decimal import Decimal as Dec, localcontext
from fractions import Fraction as Fr
from math import comb

BASE_PREC = 120          # decimal digits for all non-integer-resolving work
GUARD = 60               # extra digits beyond digits(t) when resolving an exact integer t
GRID = [(r, f) for r in range(2, 7) for f in range(r, r + 5)]
TABLE2 = {(3, 3): 94, (3, 4): 373, (4, 4): 207, (4, 5): 766, (4, 6): 2296, (5, 5): 371}
SAMPLE_T = [10 ** 3, 10 ** 6, 10 ** 12, 10 ** 24, 10 ** 48]
sys.set_int_max_str_digits(0)
REPO = os.environ.get("P1_REPO", os.path.dirname(os.path.dirname(os.path.abspath(__file__))))


# ------------------------------------------------------------------ decimal helpers
def D(x):
    """Fraction/int/Decimal -> Decimal in the current context."""
    if isinstance(x, Fr):
        return Dec(x.numerator) / Dec(x.denominator)
    return +Dec(x)


_LN2 = {}


def ln2():
    from decimal import getcontext
    p = getcontext().prec
    if p not in _LN2:
        _LN2[p] = Dec(2).ln()
    return _LN2[p]


def log2(x):
    """log2 of a positive int / Fraction / Decimal. Exact for integer powers of 2."""
    if isinstance(x, int) and x > 0 and x & (x - 1) == 0:
        return Dec(x.bit_length() - 1)
    return D(x).ln() / ln2()


def pow2(y):
    return (D(y) * ln2()).exp()


def prec_for_bits(u):
    """digits needed to resolve integers near 2^u."""
    return max(BASE_PREC, int(float(u) * 0.30103) + GUARD)


def ceil_dec(x):
    i = int(x.to_integral_value(rounding="ROUND_CEILING"))
    return i


def sci(u, nd=4):
    """2^u as a short scientific string (u Decimal)."""
    with localcontext() as ctx:
        ctx.prec = BASE_PREC
        l10 = D(u) * Dec(2).log10()
        e = int(l10.to_integral_value(rounding="ROUND_FLOOR"))
        mant = Dec(10) ** (l10 - e)
        return f"{float(mant):.{nd}f}e{e}"


# ------------------------------------------------------------------ parameters
def params(r, f):
    M = comb(f, r)
    a = Fr(1, 2 * M * (r - 1))
    b = Fr(1, r - 1) + Fr(1, 4 * M * (r - 1) ** 2)
    c1 = Fr(r - 1, 4 * M * (r - 1) + 1)
    assert 1 / b == r - 1 - c1
    beta1 = 1 / b
    c2 = Fr(1, M + 1)
    beta2 = r - 1 - c2
    m = Fr(M, M + 1)
    K = r * 2 ** (r + 5) * (2 * f) ** f
    return dict(r=r, f=f, M=M, a=a, b=b, c1=c1, beta1=beta1, c2=c2, beta2=beta2, m=m, K=K)


# ------------------------------------------------------------------ v1 threshold
def v1_conds(p, lam):
    """(i, D1, D2) margins at real lam (Decimal); condition holds iff margin >= 0."""
    r, f, a, b, M = p["r"], p["f"], D(p["a"]), D(p["b"]), p["M"]
    L = pow2(lam)
    log2e = 1 / ln2()
    mi = min(L - log2(max(2 * f, r * r)), a * lam - 1, b * lam - 1,
             (L / 2 - log2e) - b * lam)
    m1 = (a / 2) * lam - (r + 4) - log2(log2e + a * lam)
    coeff = D(1 - p["b"] * (r - 2) - p["a"] * M)
    m2 = coeff * lam - (log2(r) + (r + 5) + f * log2(2 * f))
    return mi, m1, m2


def v1_threshold(p):
    """lam* (Decimal, high precision), binding condition, t0_v1 (exact int), certificate."""
    r, f, M = p["r"], p["f"], p["M"]
    a, b = p["a"], p["b"]
    # first pass at base precision to learn the size of b*lam*
    lam_est = None
    for pass_no in range(2):
        prec = BASE_PREC if pass_no == 0 else prec_for_bits(D(b) * lam_est + 10)
        with localcontext() as ctx:
            ctx.prec = prec
            eps = Dec(10) ** (-(prec - 15))
            log2e = 1 / ln2()
            # D2: linear, exact root  (const is exact when r and 2f are powers of 2)
            coeff = D(1 - b * (r - 2) - a * M)
            assert coeff > 0
            lam2 = (log2(r) + (r + 5) + f * log2(2 * f)) / coeff
            # D1: phi(lam) = (a/2)lam - (r+4) - log2(log2e + a lam), convex, phi(0) < 0
            A = D(a)
            phi = lambda x: (A / 2) * x - (r + 4) - log2(log2e + A * x)
            dphi = lambda x: A / 2 - A / ((log2e + A * x) * ln2())
            if lam_est is None:
                x = D(2 * (r + 4 + 20)) / A
                while phi(x) < 0:
                    x *= 2
            else:
                x = +lam1_est             # refine the base-precision root
            for _ in range(200):        # Newton from the right: monotone convergence
                nx = x - phi(x) / dphi(x)
                if abs(nx - x) <= eps * abs(x):
                    x = nx
                    break
                x = nx
            lam1 = x
            # (i): a lam >= 1, b lam >= 1, L >= log2 max(2f,r^2); the sqrt condition is
            # checked at lam* below (it holds for all lam >= 4 since b <= 5/4).
            lami = max(1 / D(a), 1 / D(b), log2(log2(max(2 * f, r * r))))
            cands = {"D1": lam1, "D2": lam2, "i": lami}
            binding = max(cands, key=lambda k: cands[k])
            lam_star = cands[binding]
            lam_est = lam_star
            lam1_est = lam1
    with localcontext() as ctx:
        ctx.prec = prec
        assert lam_star >= 4
        assert v1_conds(p, lam_star)[0] >= 0
        y = D(b) * lam_star                          # log2 t0-ish
        t0 = max(2, ceil_dec(pow2(y)) - 1)
        # direct certification: t0 satisfies (t0+1)^(1/b) >= 2^lam*, t0-1 does not.
        lam_at = lambda t: log2(t + 1) / D(b)        # lam corresponding to n* for this t
        ok_t0 = [mg >= -eps for mg in v1_conds(p, lam_at(t0))]
        ok_prev = [mg >= -eps for mg in v1_conds(p, lam_at(t0 - 1))] if t0 > 2 else None
        assert all(ok_t0), (r, f, "t0 fails")
        assert ok_prev is None or not all(ok_prev), (r, f, "t0-1 passes")
        # margins of the binding condition, in units of the rounding tolerance
        idx = {"i": 0, "D1": 1, "D2": 2}[binding]
        marg = (v1_conds(p, lam_at(t0))[idx], v1_conds(p, lam_at(t0 - 1))[idx] if t0 > 2 else None)
        res = dict(lam1=lam1, lam2=lam2, lami=lami, lam_star=lam_star, binding=binding,
                   y=y, t0=t0, margin=marg, eps=eps)
        # least integer lambda at which (i),(D1),(D2) all hold (Table 2 convention)
        lam_int = ceil_dec(lam_star)
        if all(mg >= 0 for mg in v1_conds(p, Dec(lam_int - 1))):
            lam_int -= 1
        res["lam_int"] = lam_int
        res["blam_int"] = D(b) * lam_int
        return res


# ------------------------------------------------------------------ v2 threshold
def v2_threshold(p):
    M = p["M"]
    # solve u + log2 u = M+1 (u = log2 t), then resolve the integer exactly
    with localcontext() as ctx:
        ctx.prec = BASE_PREC
        u = D(M + 1)
        for _ in range(200):
            g = u + log2(u) - (M + 1)
            nu = u - g / (1 + 1 / (u * ln2()))
            if abs(nu - u) < Dec(10) ** -(BASE_PREC - 20):
                u = nu
                break
            u = nu
    with localcontext() as ctx:
        ctx.prec = prec_for_bits(u + 2)
        ok = lambda t: t >= 2 and log2(t) + log2(log2(t)) - (M + 1) >= 0
        t = max(2, ceil_dec(pow2(u)) - 1)
        while not ok(t):
            t += 1
        while t > 2 and ok(t - 1):
            t -= 1
        # certification margin at t0 and t0-1 (log2 t + log2 log2 t - (M+1))
        mg = lambda t: log2(t) + log2(log2(t)) - (M + 1) if t > 1 else Dec(-1)
        return dict(t0=t, margin=(mg(t), mg(t - 1)), u=log2(t))


# ------------------------------------------------------------------ bound values
def log2B1(p, t):
    return D(p["beta1"]) * log2(t + 1)


def log2B2(p, t):
    return log2(p["K"]) + D(p["beta2"]) * log2(t) + D(p["m"]) * log2(log2(t))


def delta_u(p, u):
    """Dlt as a function of real u = log2 t (u >= 1)."""
    t = pow2(u)
    return (D(p["beta1"]) * log2(t + 1) - log2(p["K"]) - D(p["beta2"]) * u
            - D(p["m"]) * log2(u))


def crossover(p):
    """least integer t >= 2 with B2(t) < B1(t); convexity gives uniqueness."""
    with localcontext() as ctx:
        ctx.prec = BASE_PREC
        assert log2B1(p, 2) - log2B2(p, 2) < 0
        lo, hi = Dec(1), Dec(2)
        while delta_u(p, hi) <= 0:
            lo, hi = hi, hi * 2
        for _ in range(400):            # bisection on u to ~1e-100
            mid = (lo + hi) / 2
            if delta_u(p, mid) > 0:
                hi = mid
            else:
                lo = mid
            if hi - lo < Dec(10) ** -100:
                break
        u_star = hi
    with localcontext() as ctx:
        ctx.prec = prec_for_bits(u_star + 2)
        # Newton refinement of the real root u* to full precision (needed to resolve 2^u*)
        b1, b2, m = D(p["beta1"]), D(p["beta2"]), D(p["m"])
        u = +u_star
        tol = Dec(10) ** (-(ctx.prec - 20))
        for _ in range(100):
            s2 = pow2(u)
            du = b1 * s2 / (s2 + 1) - b2 - m / (u * ln2())
            nu = u - delta_u(p, u) / du
            if abs(nu - u) <= tol * u:
                u = nu
                break
            u = nu
        u_star = u
        dl = lambda t: log2B1(p, t) - log2B2(p, t)
        t = max(2, ceil_dec(pow2(u_star)))
        while dl(t) <= 0:
            t += 1
        while t > 2 and dl(t - 1) > 0:
            t -= 1
        eps = Dec(10) ** (-(ctx.prec - 15))
        marg = (dl(t), dl(t - 1))
        assert marg[0] > 1000 * eps and (t == 2 or -marg[1] > 1000 * eps), (p["r"], p["f"])
        return dict(t=t, u=log2(t), u_lo=lo, u_hi=hi, margin=marg, eps=eps)


# ------------------------------------------------------------------ corollary t0(c)
def corollary_t0(p, c):
    """least integer t >= 2 with t^(1/(M+1)-c) >= K (log2 t)^m, i.e.
    h(u) = delta*u - log2 K - m*log2 u >= 0 (h convex, h(1) < 0 => holds for all larger t).
    Also returns the explicit tangent-line sufficient value
    u_bound = (2/delta) (log2 K + m log2(2m/(e*delta*ln2)))."""
    delta = p["c2"] - c
    assert delta > 0
    with localcontext() as ctx:
        ctx.prec = BASE_PREC
        dd, k, m = D(delta), log2(p["K"]), D(p["m"])
        h = lambda u: dd * u - k - m * log2(u)
        lo, hi = Dec(1), Dec(2)
        while h(hi) < 0:
            lo, hi = hi, hi * 2
        for _ in range(400):
            mid = (lo + hi) / 2
            if h(mid) >= 0:
                hi = mid
            else:
                lo = mid
            if hi - lo < Dec(10) ** -60:
                break
        u_root = hi
        x0 = 2 * m / (dd * ln2())
        u_bound = (2 / dd) * (k + m * log2(x0 / Dec(1).exp()))
        assert h(u_bound) >= 0
        return dict(delta=delta, u_root=u_root, u_bound=u_bound)


# ------------------------------------------------------------------ cross-check with thresholds.py
def thresholds_least_lambda():
    sys.dont_write_bytecode = True
    import importlib.util
    path = os.path.join(REPO, "computations", "thresholds.py")
    spec = importlib.util.spec_from_file_location("p1_thresholds", path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod.least_lambda


# ------------------------------------------------------------------ report
def fe(x):
    return "None" if x is None else format(+Dec(x).normalize(), ".3e") if x != 0 else "0 (exact)"


def fmt(x, nd=3):
    return f"{float(x):.{nd}f}"


def main(argv):
    exact = "--exact" in argv
    check_thr = "--check-thresholds" in argv
    rows = {}
    for (r, f) in GRID:
        p = params(r, f)
        v1 = v1_threshold(p)
        v2 = v2_threshold(p)
        cx = crossover(p)
        rows[(r, f)] = (p, v1, v2, cx)

    if exact:
        print("# Exact integers (decimal). t0_v1 = least t at which v1 is proved; t0_v2 = least t")
        print("# with t log2 t >= 2^(M+1); tstar = least t >= 2 with v2 bound < v1 bound.")
        for (r, f), (p, v1, v2, cx) in rows.items():
            print(f"(r,f)=({r},{f}) M={p['M']}")
            print(f"  t0_v1 = {v1['t0']}")
            print(f"  t0_v2 = {v2['t0']}")
            print(f"  tstar = {cx['t']}")
        return 0

    print(f"compare.py: BASE_PREC={BASE_PREC} digits, GUARD={GUARD}; grid r=2..6, f=r..r+4")
    print()
    print("=== 1. Exponent savings (asymptotic): v2 saving 1/(M+1) vs v1 saving c ===")
    print("ratio (1/(M+1))/c = (4M(r-1)+1)/((M+1)(r-1));  gap = 1/(M+1)-c = ((3M-1)(r-1)+1)/((M+1)(4M(r-1)+1))")
    print(f"{'(r,f)':7s} {'M':>4s} {'c_v1':>16s} {'1/(M+1)':>9s} {'ratio':>18s} {'ratio~':>7s} {'beta1=r-1-c':>12s} {'beta2':>9s} {'gap':>9s}")
    for (r, f), (p, v1, v2, cx) in rows.items():
        ratio = p["c2"] / p["c1"]
        gap = p["c2"] - p["c1"]
        assert ratio == Fr(4 * p["M"] * (r - 1) + 1, (p["M"] + 1) * (r - 1))
        assert gap == Fr((3 * p["M"] - 1) * (r - 1) + 1, (p["M"] + 1) * (4 * p["M"] * (r - 1) + 1))
        print(f"({r},{f})  {p['M']:4d} {str(p['c1']):>9s}={float(p['c1']):.4f} {'1/'+str(p['M']+1):>9s}"
              f" {str(ratio):>18s} {float(ratio):7.4f} {float(p['beta1']):12.6f} {float(p['beta2']):9.6f} {float(gap):9.6f}")
    print()

    print("=== 2. Applicability thresholds (least t at which each bound is proved) ===")
    print("v1: lam* = least real lam with (i),(D1),(D2) for all larger lam; t0_v1 = ceil(2^(b lam*)) - 1.")
    print("    lam_int = least integer lam (Table 2 convention); b*lam_int is the Table-2 'log t0' column.")
    print("v2: t0_v2 = least integer t >= 2 with t log2 t >= 2^(M+1).")
    print(f"{'(r,f)':7s} {'M':>4s} {'bind':>4s} {'lam*':>14s} {'lam_int':>8s} {'log2 t0_v1':>14s} {'t0_v1':>12s} {'digits':>6s} | {'t0_v2':>22s} {'log2 t0_v2':>10s}")
    for (r, f), (p, v1, v2, cx) in rows.items():
        t0v2 = str(v2["t0"]) if v2["t0"] < 10 ** 21 else sci(v2["u"])
        print(f"({r},{f})  {p['M']:4d} {v1['binding']:>4s} {fmt(v1['lam_star'], 6):>14s} {v1['lam_int']:8d}"
              f" {fmt(log2(v1['t0']), 6):>14s} {sci(log2(v1['t0']), 3):>12s} {len(str(v1['t0'])):6d} |"
              f" {t0v2:>22s} {fmt(v2['u'], 4):>10s}")
    print("component roots (lam_D1, lam_D2, lam_i):")
    for (r, f), (p, v1, v2, cx) in rows.items():
        print(f"  ({r},{f}) lam_D1={fmt(v1['lam1'], 6)} lam_D2={fmt(v1['lam2'], 6)} lam_i={fmt(v1['lami'], 3)}"
              f"  binding-margin at t0_v1={fe(v1['margin'][0])}, at t0_v1-1={fe(v1['margin'][1])}"
              f"  (tolerance {fe(v1['eps'])})")
    print("v2 threshold margins log2 t + log2 log2 t - (M+1) at t0_v2, t0_v2-1:")
    for (r, f), (p, v1, v2, cx) in rows.items():
        print(f"  ({r},{f}) {fe(v2['margin'][0])}, {fe(v2['margin'][1])}")
    print("Table 2 reproduction (least integer lambda):")
    for k, want in TABLE2.items():
        got = rows[k][1]["lam_int"]
        print(f"  {k}: {got} (paper {want}) {'OK' if got == want else 'MISMATCH'}")
    print()

    print("=== 3. Bound values: log2 of the bound on log2 R  (= bound on log2 log2 R) ===")
    print("columns: t, log2 t, v1 value [proved?], v2 value [proved?], v1-v2 (positive = v2 stronger)")
    for (r, f), (p, v1, v2, cx) in rows.items():
        print(f"-- (r,f)=({r},{f}) M={p['M']}  log2 K={fmt(log2(p['K']), 4)}")
        pts = [("t0_v2", v2["t0"]), ("t0_v1", v1["t0"])] + [(f"1e{len(str(t)) - 1}", t) for t in SAMPLE_T]
        pts.sort(key=lambda z: z[1])
        for name, t in pts:
            with localcontext() as ctx:
                ctx.prec = prec_for_bits(log2(t) + 2)
                b1, b2 = log2B1(p, t), log2B2(p, t)
                lt = log2(t)
            ok1 = "proved" if t >= v1["t0"] else "NOT proved"
            ok2 = "proved" if t >= v2["t0"] else "NOT proved"
            print(f"   {name:>6s} log2t={float(lt):12.4f}  v1={float(b1):13.4f} [{ok1:10s}]"
                  f"  v2={float(b2):13.4f} [{ok2:10s}]  v1-v2={float(b1 - b2):+11.4f}")
    print()

    print("=== 4. Crossover t* = least t with v2 bound < v1 bound (unique: Dlt convex in log2 t) ===")
    print("v2 >= v1 for 2 <= t < t*; v2 < v1 for all t >= t*.  Regions: only-v2-proved = [t0_v2, t0_v1);")
    print("both proved, v2 WEAKER = [t0_v1, t*);  v2 stronger = [t*, inf).")
    print(f"{'(r,f)':7s} {'M':>4s} {'log2 t*':>14s} {'t*':>12s} {'log2 t0_v1':>12s} {'log2 t0_v2':>10s} {'both-proved, v2 weaker':>26s}")
    for (r, f), (p, v1, v2, cx) in rows.items():
        lt0 = log2(v1["t0"])
        weak = (f"log2 t in [{float(lt0):.2f}, {float(cx['u']):.2f})" if cx["t"] > v1["t0"]
                else "none (t* <= t0_v1)")
        print(f"({r},{f})  {p['M']:4d} {fmt(cx['u'], 6):>14s} {sci(cx['u'], 3):>12s} {fmt(lt0, 3):>12s}"
              f" {fmt(v2['u'], 3):>10s} {weak:>26s}")
    print("certification: Dlt(t*) > 0 > Dlt(t*-1) with margins (tolerance per pair in brackets);")
    print("(t* resolved as an exact integer at precision digits(t*)+GUARD; log2 t* to 15 decimals):")
    for (r, f), (p, v1, v2, cx) in rows.items():
        print(f"  ({r},{f}) Dlt(t*)={fe(cx['margin'][0])} Dlt(t*-1)={fe(cx['margin'][1])}"
              f" [tol {fe(cx['eps'])}]  log2 t* = {fmt(cx['u'], 15)}")
    print("exact t* (integers <= 10^30 shown; all exact integers: compare.py --exact):")
    for (r, f), (p, v1, v2, cx) in rows.items():
        if cx["t"] <= 10 ** 30:
            print(f"  ({r},{f}) t* = {cx['t']}")
    print()

    print("=== 5. Corollary form: log2 R < t^(r-1-c) for every c < 1/(M+1) once t >= t0(c) ===")
    print("t0(c) = 2^u_root (h convex, so it holds for all t >= t0(c)); explicit sufficient bound")
    print("u_bound = (2/delta)(log2 K + m log2(2m/(e delta ln2))), delta = 1/(M+1) - c, m = M/(M+1).")
    print("(t >= t0(c) already implies t log2 t >= 2^(M+1) since u_root > (M+1) log2 K.)")
    print(f"{'(r,f)':7s} {'c':>10s} {'c/c*':>6s} {'log2 t0(c)':>12s} {'u_bound':>12s} {'v1 log2 t0 (its own c)':>24s}")
    for (r, f), (p, v1, v2, cx) in rows.items():
        cs = [("c_v1", p["c1"]), ("0.5c*", p["c2"] / 2), ("0.9c*", p["c2"] * Fr(9, 10)), ("0.99c*", p["c2"] * Fr(99, 100))]
        for name, c in cs:
            cr = corollary_t0(p, c)
            extra = fmt(log2(v1["t0"]), 3) if name == "c_v1" else ""
            print(f"({r},{f})  {name:>10s} {float(c / p['c2']):6.3f} {fmt(cr['u_root'], 3):>12s} {fmt(cr['u_bound'], 3):>12s} {extra:>24s}")
    print()

    if check_thr:
        print("=== Cross-check vs computations/thresholds.py least_lambda (read-only import) ===")
        ll = thresholds_least_lambda()
        allok = True
        for (r, f), (p, v1, v2, cx) in rows.items():
            M, c, lam, binding, b = ll(r, f)
            ok = lam == v1["lam_int"]
            allok &= ok
            print(f"  ({r},{f}) thresholds.py lambda={lam} ({'/'.join(binding)})  compare.py lam_int={v1['lam_int']}"
                  f" ({v1['binding']})  {'OK' if ok else 'DIFF'}")
        print("  ALL AGREE" if allok else "  SOME DIFFER")
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
