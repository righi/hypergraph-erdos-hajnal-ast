import P1Lean.Defs

/-!
# Supplementary Theorem B — NOT PROVED (statement only)

This file records the statement of the supplementary **Theorem B** of proof-v3.md (§5), together
with the auxiliary admissibility statement for `β(k,K)`. **Neither is proved in this library.**
Their proofs would need the k-uniform Rödl–Schacht regularity machinery (Theorem 4), which is not
formalised.

The statements are given as `Prop`-valued definitions (`P1.Unproved.betaB_spec`,
`P1.Unproved.theoremB`), so they are type-checked by `lake build` but no theorem asserts them,
and there is no `sorry`. Nothing else in the library imports this file; in particular Theorems C
and D, Theorem 1, Corollaries 2–3 and Lemma 6.1 do not depend on it.
-/

universe u

namespace P1

/-- `β(k,K) = max{x ∈ [0,1/2] : h(x) ≤ 2^{−(2k+3)} K^{−(k−1)}}` (Theorem B). The set contains
`0` and is bounded by `1/2`, and closed (h continuous), so the `sSup` is the max. -/
noncomputable def betaB (k : ℕ) (K : ℝ) : ℝ :=
  sSup {x : ℝ | 0 ≤ x ∧ x ≤ 1 / 2 ∧ hb x ≤ (2 : ℝ) ^ (-(2 * (k : ℝ) + 3)) * K ^ (-((k : ℝ) - 1))}

namespace Unproved

-- Hypothesis binders keep their names, as in the paper, even where the conclusion does not mention them.
set_option linter.unusedVariables false

/-- **NOT PROVED — statement only (supplementary Theorem B).**
The `β(k,K)` of Theorem B is admissible: `0 < β ≤ 1/2` and `h(β) ≤ 2^{−(2k+3)}K^{−(k−1)}`
(so `betaB` is a genuine maximum, not a junk `sSup`). -/
def betaB_spec : Prop :=
  ∀ (k : ℕ) (K : ℝ) (hK : 0 < K),
    0 < betaB k K ∧ betaB k K ≤ 1 / 2 ∧
      hb (betaB k K) ≤ (2 : ℝ) ^ (-(2 * (k : ℝ) + 3)) * K ^ (-((k : ℝ) - 1))

/-- **NOT PROVED — statement only (supplementary Theorem B).**
**Theorem B.** `k ≥ 2`, `K > 0`, `β = β(k,K)`. For every `c ∈ (0,1]` there is
`N_0(k,K,c)` such that: if `P` has at least `cN^k` simplices, `N ≥ N_0` and
`|G| ≥ (1−β)|Σ|`, then `G ⊇ K^{(k)}(t,…,t)` with `t = ⌈K (log N)^{1/(k−1)}⌉`.
`N_0` is chosen before `V, P, G` (and the ambient type) — it depends only on `k, K, c`. -/
def theoremB : Prop :=
  ∀ (k : ℕ) (hk : 2 ≤ k) (K : ℝ) (hK : 0 < K) (c : ℝ) (hc0 : 0 < c) (hc1 : c ≤ 1),
    ∃ N₀ : ℕ, ∀ (N : ℕ), N₀ ≤ N →
      ∀ {α : Type u} [DecidableEq α] (V : Fin k → Finset α), PairwiseDisjointClasses V →
        (∀ i, (V i).card = N) →
        ∀ P : Finset (Finset α), IsPartiteGraph k V P →
          c * (N : ℝ) ^ k ≤ ((simplices V P).card : ℝ) →
          ∀ G : Finset (Fin k → α), G ⊆ simplices V P →
            (1 - betaB k K) * ((simplices V P).card : ℝ) ≤ (G.card : ℝ) →
            PartiteContainsK V G ⌈K * Real.logb 2 N ^ (1 / ((k : ℝ) - 1))⌉₊

end Unproved

end P1
