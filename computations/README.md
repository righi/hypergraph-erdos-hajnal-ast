# Computations

Python 3 scripts (standard library only: `fractions`, `decimal`, `math`,
`itertools`, `random`; no network access, no third-party packages) that
regenerate every numerical table and computational claim of the paper
`paper/entropy-defect-blowup-AST.tex`. Each script prints its values next to
the values printed in the manuscript and exits with status 0 only if they all
agree (or, for the test scripts, if every check passes).

Run all of them from the repository root (total running time about 5 seconds):

```sh
for s in kst_table thresholds small_claims entropy_checks embedding_checks; do
  python3 computations/$s.py || exit 1
done
```

or, equivalently, `make -C paper computations`.

| Script | Command | Reproduces |
|---|---|---|
| `kst_table.py` | `python3 computations/kst_table.py` | Table 1 (`tab:kst`, Section 5.1): `t_ours`, `t_KST`, ratio, exact limit and eta->0 asymptotic for eta in {0.25, 0.1, 0.01, 0.001} at L = log2 N = 10^5. |
| `thresholds.py` | `python3 computations/thresholds.py` | Table 2 (`tab:thresh`, Section 8): M, c, least integer lambda = log2 log2 n at which conditions (i), (D1), (D2) of the proof of Theorem D all hold, the binding condition, and floor(b*lambda) ~ log2 t_0; the closed form lambda = 207 for (r,f) = (4,4); and validity of all conditions for every integer in [lambda, lambda + 10^4]. |
| `small_claims.py` | `python3 computations/small_claims.py` | (a) Section 10 ("Supplementary computations"): at rho = 1/2 the least n with eps*n^k >= 1 is 60 for (k,f) = (4,5); (b) Proposition 5.1(ii): the constant 2.248 (exact threshold 2.2479...) and ln 10 > 2.248; (c) Remark 6.2(1): C(f,3) < 3f^2 exactly for f <= 20, and the comparison of eps in Lemma 6.1 with Conlon-Fox-Sudakov's for 3 <= f <= 20 and f >= 21 at every rho in (0,1/2]; (d) c = 2/(8M+1) for r = 3. |
| `entropy_checks.py` | `python3 computations/entropy_checks.py` | Section 10: exhaustive tests of Lemma 3.2 (Mubayi's inequality), Proposition 3.3 (entropy form) and Lemma 4.1 (entropy split) on all instances with (k,N,s) in {(2,2,1),(2,2,2),(2,2,3),(2,3,1),(2,3,2),(3,2,1),(3,2,2)}. |
| `embedding_checks.py` | `python3 computations/embedding_checks.py` | Section 10: tests of the proof of Lemma 6.1 on random small instances (fixed seed): the fibre claim (alpha), the counting recursion (the Claim), and contrapositive certificate extraction on hosts with Z_M empty, including all induced-F-free hosts. |

Theorem/section numbers refer to the compiled PDF
`paper/entropy-defect-blowup-AST.pdf`.

## Notes

* `thresholds.py` evaluates the conditions in the log2 domain
  (L = 2^lambda is far beyond floating-point range); the coefficient of lambda
  in (D2) is exact (`Fraction`), so the equality case lambda = 207 at
  (r,f) = (4,4) is decided exactly. The smallest margin in (D1) at the reported
  lambda is about 0.003 (in log2 units), far above rounding error.
* `kst_table.py` uses 50-digit `decimal` arithmetic. In the
  Kovari-Sos-Turan condition the correction terms i/N (N = 2^100000) are
  below 2^-99000 and cannot affect the result; the script asserts that the
  margin at the reported t is larger than 1e-9.
* The test scripts (`entropy_checks.py`, `embedding_checks.py`) are evidence
  of internal consistency only; the Lean formalization supersedes them for
  the formally verified results.
