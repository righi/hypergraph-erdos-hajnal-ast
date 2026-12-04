import P1Lean.Defs

/-!
# Statements of Theorem D, part (D-v2), and Corollary D′, as `Prop`-valued specifications

This file only *states* results (no theorems, no proofs), in the style of `Statements.lean`, which
is unchanged. `FinalV2.lean` proves each `P1.Spec.X` below by a theorem `P1.X_final` whose declared
type is literally the constant `P1.Spec.X`.

Notation: `M = C(f,r)` is written `f.choose r`; logarithms are `Real.logb 2`; real powers are
`Real.rpow` (`x ^ (y : ℝ)`); `e = Real.exp 1`, `ln 2 = Real.log 2`.

* `K = r·2^{r+5}·(2f)^f`
* `T(t) = t^{r−1−1/(M+1)} · (log₂ t)^{M/(M+1)}`
* admissibility of `t`: `t ≥ 2` an integer with `t·log₂ t ≥ 2^{M+1}`.
-/

namespace P1

/-- The threshold exponent `x₀(F,c)` of Corollary D′ of the manuscript:
`x₀ = (2/δ)·[log₂ K + (M/(M+1))·max(0, log₂(2M/(e·δ·(M+1)·ln 2)))]`, `δ = 1/(M+1) − c`. -/
noncomputable def thrXv2 (r f : ℕ) (c : ℝ) : ℝ :=
  2 / (1 / ((f.choose r : ℝ) + 1) - c) *
    (Real.logb 2 ((r : ℝ) * 2 ^ (r + 5) * (2 * f : ℝ) ^ f) +
      (f.choose r : ℝ) / ((f.choose r : ℝ) + 1) *
        max 0 (Real.logb 2 (2 * (f.choose r : ℝ) /
          (Real.exp 1 * (1 / ((f.choose r : ℝ) + 1) - c) * ((f.choose r : ℝ) + 1) *
            Real.log 2))))

namespace Spec

set_option linter.unusedVariables false

/-- **Theorem D, part (D-v2), main part.** `r ≥ 2`, `F` an r-graph on `f ≥ r` vertices, `M = C(f,r)`,
`t ≥ 2` an integer with `t log₂ t ≥ 2^{M+1}`. If `log₂ n ≥ K·T(t)` then every induced-`F`-free
r-graph `H` on `n` vertices has `H` or `H̄` containing `K^{(r)}(t,…,t)`. -/
def theoremDv2 : Prop :=
  ∀ (r f : ℕ) (hr : 2 ≤ r) (hf : r ≤ f) (F : Finset (Finset (Fin f))) (hF : IsUniform r F)
    (t : ℕ) (ht : 2 ≤ t) (hadm : (2 : ℝ) ^ (f.choose r + 1) ≤ (t : ℝ) * Real.logb 2 t)
    (n : ℕ)
    (hn : (r : ℝ) * 2 ^ (r + 5) * (2 * f : ℝ) ^ f *
        ((t : ℝ) ^ ((r : ℝ) - 1 - 1 / ((f.choose r : ℝ) + 1)) *
          Real.logb 2 t ^ ((f.choose r : ℝ) / ((f.choose r : ℝ) + 1)))
        ≤ Real.logb 2 n)
    (H : Finset (Finset (Fin n))) (hH : IsUniform r H) (hHF : ¬ HasInducedCopy r F H),
    ContainsK r t H ∨ ContainsK r t (compl r H)

/-- **Theorem D, part (D-v2): the explicit log bound.** Under the same hypotheses on `r, f, F, t`,
every `n` admitting a Ramsey witness satisfies
`log₂ n < K · t^{r−1−1/(M+1)} · (log₂ t)^{M/(M+1)}`, `K = r·2^{r+5}·(2f)^f`. -/
def theoremDv2_ramsey : Prop :=
  ∀ (r f : ℕ) (hr : 2 ≤ r) (hf : r ≤ f) (F : Finset (Finset (Fin f))) (hF : IsUniform r F)
    (t : ℕ) (ht : 2 ≤ t) (hadm : (2 : ℝ) ^ (f.choose r + 1) ≤ (t : ℝ) * Real.logb 2 t)
    (n : ℕ), RamseyWitness r F t n →
      Real.logb 2 n < (r : ℝ) * 2 ^ (r + 5) * (2 * f : ℝ) ^ f *
        ((t : ℝ) ^ ((r : ℝ) - 1 - 1 / ((f.choose r : ℝ) + 1)) *
          Real.logb 2 t ^ ((f.choose r : ℝ) / ((f.choose r : ℝ) + 1)))

/-- **Theorem D, part (D-v2), via `ramseyR`**: the witness set is bounded (so `R_{r,F}(t)` is finite and
the `sSup` is not the junk value) and `log₂ R_{r,F}(t) < K·T(t)`. -/
def theoremDv2_ramseyR : Prop :=
  ∀ (r f : ℕ) (hr : 2 ≤ r) (hf : r ≤ f) (F : Finset (Finset (Fin f))) (hF : IsUniform r F)
    (t : ℕ) (ht : 2 ≤ t) (hadm : (2 : ℝ) ^ (f.choose r + 1) ≤ (t : ℝ) * Real.logb 2 t),
    BddAbove {n | RamseyWitness r F t n} ∧
      Real.logb 2 (ramseyR r F t) < (r : ℝ) * 2 ^ (r + 5) * (2 * f : ℝ) ^ f *
        ((t : ℝ) ^ ((r : ℝ) - 1 - 1 / ((f.choose r : ℝ) + 1)) *
          Real.logb 2 t ^ ((f.choose r : ℝ) / ((f.choose r : ℝ) + 1)))

/-- **Corollary D′, explicit form.** For every `c < 1/(M+1)` and every admissible `t` with
`t ≥ 2^{x₀(F,c)}`, every Ramsey witness size `n` has `log₂ n < t^{r−1−c}`. (Admissibility is
upward closed in `t`, see `admissible_mono`, so the two conditions on `t` together say exactly
`t ≥ t₀(F,c) = max(2^{x₀}, least admissible t)`, the threshold of Corollary D′.) -/
def theoremDv2_power : Prop :=
  ∀ (r f : ℕ) (hr : 2 ≤ r) (hf : r ≤ f) (F : Finset (Finset (Fin f))) (hF : IsUniform r F)
    (c : ℝ) (hc : c < 1 / ((f.choose r : ℝ) + 1))
    (t : ℕ) (ht : 2 ≤ t) (hadm : (2 : ℝ) ^ (f.choose r + 1) ≤ (t : ℝ) * Real.logb 2 t)
    (hx : (2 : ℝ) ^ thrXv2 r f c ≤ t)
    (n : ℕ), RamseyWitness r F t n → Real.logb 2 n < (t : ℝ) ^ ((r : ℝ) - 1 - c)

/-- **Corollary D′, single explicit integer threshold.** For every `c < 1/(M+1)` and every
integer `t ≥ max(⌈2^{x₀(F,c)}⌉, 2^{M+1})`, every Ramsey witness size `n` has
`log₂ n < t^{r−1−c}`. -/
def theoremDv2_power_nat : Prop :=
  ∀ (r f : ℕ) (hr : 2 ≤ r) (hf : r ≤ f) (F : Finset (Finset (Fin f))) (hF : IsUniform r F)
    (c : ℝ) (hc : c < 1 / ((f.choose r : ℝ) + 1))
    (t : ℕ) (ht : max ⌈(2 : ℝ) ^ thrXv2 r f c⌉₊ (2 ^ (f.choose r + 1)) ≤ t)
    (n : ℕ), RamseyWitness r F t n → Real.logb 2 n < (t : ℝ) ^ ((r : ℝ) - 1 - c)

/-- **Corollary D′, `∃ t₀` form** (the shape of v1's `theoremD_ramsey`): every `c < 1/(M+1)`
is a valid power saving for all large `t`, with `R_{r,F}(t)` finite. -/
def theoremDv2_power_ramseyR : Prop :=
  ∀ (r f : ℕ) (hr : 2 ≤ r) (hf : r ≤ f) (F : Finset (Finset (Fin f))) (hF : IsUniform r F)
    (c : ℝ) (hc : c < 1 / ((f.choose r : ℝ) + 1)),
    ∃ t₀ : ℕ, ∀ t, t₀ ≤ t → BddAbove {n | RamseyWitness r F t n} ∧
      Real.logb 2 (ramseyR r F t) < (t : ℝ) ^ ((r : ℝ) - 1 - c)

end Spec

end P1
