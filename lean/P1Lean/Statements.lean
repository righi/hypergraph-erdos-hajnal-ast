import P1Lean.Defs

/-!
# Main statements of proof-v3.md, as `Prop`-valued specifications

Each main result of the paper is recorded here as a **definition of type `Prop`** in the namespace
`P1.Spec` (e.g. `P1.Spec.theorem1 : Prop`). This file contains no theorems and no proofs: it only
*states* the results. The proofs live in the other files, and `Final.lean` proves each
specification by a theorem whose declared type is literally the specification constant, e.g.

    theorem theorem1_final : Spec.theorem1 := ...

so an auditor only needs to compare the paper with this file (and `Defs.lean`).

Each specification is the universally quantified form of the corresponding theorem statement:
the binders, hypotheses and conclusion are written exactly as they would be in a
`theorem X (binders) : conclusion`, turned into `∀ (binders), conclusion`. Statements quantifying
over an arbitrary ambient type are universe-polymorphic (`Type u`).

The supplementary Theorem B is **not proved**; its statement is kept separately in
`Supplementary/TheoremBStatement.lean` and is not part of this file.

All logarithms are `Real.logb 2` (paper §0.5: "Logarithms are base 2 unless written ln"),
`hb` is binary entropy in bits, `Real.exp 1` is `e`.
-/

universe u

namespace P1

open Finset Filter Asymptotics

/-- The exponent `b = 1/(r−1) + 1/(4M(r−1)²)` of Theorem D. -/
noncomputable def expB (r M : ℕ) : ℝ := 1 / ((r : ℝ) - 1) + 1 / (4 * M * ((r : ℝ) - 1) ^ 2)

/-- The saving `c = (r−1)/(4M(r−1)+1)` of Theorem D. -/
noncomputable def saveC (r M : ℕ) : ℝ := ((r : ℝ) - 1) / (4 * M * ((r : ℝ) - 1) + 1)

namespace Spec

-- Hypothesis binders keep their names, as in the paper, even where the conclusion does not mention them.
set_option linter.unusedVariables false

/-- Inequality (1.1): `h(η) ≤ η log(e/η)` for `0 < η ≤ 1`. -/
def hb_le : Prop :=
  ∀ (η : ℝ) (h0 : 0 < η) (h1 : η ≤ 1),
    hb η ≤ η * Real.logb 2 (Real.exp 1 / η)

/-- **Theorem 1 (Entropy-Defect Blow-up Lemma).** `k ≥ 2`; `V_1,…,V_k` disjoint of size `N`;
`P` a k-partite (k−1)-graph with `σ′ > 0`; `∅ ≠ G ⊆ Σ(P)`; `2 ≤ t ≤ N`. If
`(k(2t)^{k−1}/σ′ + (2t)^k h(η′))/(1−η′) ≤ t log(N/(et)) − log k` then `G ⊇ K^{(k)}(t,…,t)`. -/
def theorem1 : Prop :=
  ∀ {α : Type u} [DecidableEq α] (k N t : ℕ) (hk : 2 ≤ k)
    (V : Fin k → Finset α) (hV : PairwiseDisjointClasses V) (hN : ∀ i, (V i).card = N)
    (P : Finset (Finset α)) (hP : IsPartiteGraph k V P)
    (hσ : 0 < sigmaDens V P N)
    (G : Finset (Fin k → α)) (hGS : G ⊆ simplices V P) (hGne : G.Nonempty)
    (ht2 : 2 ≤ t) (htN : t ≤ N)
    (hyp : ((k : ℝ) * (2 * t : ℝ) ^ (k - 1) / sigmaDens V P N
              + (2 * t : ℝ) ^ k * hb (etaDefect V P G)) / (1 - etaDefect V P G)
            ≤ (t : ℝ) * Real.logb 2 ((N : ℝ) / (Real.exp 1 * t)) - Real.logb 2 k),
    PartiteContainsK V G t

/-- **Corollary 2 (target form).** `N ≥ k²`, `σ′ ≥ σ > 0`, `η′ ≤ η ≤ 1/2`, integer
`2 ≤ t ≤ √N/e`. If `k(2t)^{k−1}/σ + (2t)^k h(η) ≤ (1/8) t log N` then `G ⊇ K^{(k)}(t,…,t)`.
(`G ≠ ∅` is not assumed: it follows from `σ′ > 0` and `η′ ≤ 1/2`.) -/
def corollary2 : Prop :=
  ∀ {α : Type u} [DecidableEq α] (k N t : ℕ) (hk : 2 ≤ k)
    (V : Fin k → Finset α) (hV : PairwiseDisjointClasses V) (hN : ∀ i, (V i).card = N)
    (P : Finset (Finset α)) (hP : IsPartiteGraph k V P)
    (G : Finset (Fin k → α)) (hGS : G ⊆ simplices V P)
    (σ η : ℝ) (hσ0 : 0 < σ) (hσ : σ ≤ sigmaDens V P N)
    (hη : etaDefect V P G ≤ η) (hη2 : η ≤ 1 / 2)
    (hNk : k ^ 2 ≤ N) (ht2 : 2 ≤ t) (htN : (t : ℝ) ≤ Real.sqrt N / Real.exp 1)
    (hyp : (k : ℝ) * (2 * t : ℝ) ^ (k - 1) / σ + (2 * t : ℝ) ^ k * hb η
            ≤ (1 / 8) * t * Real.logb 2 N),
    PartiteContainsK V G t

/-- **Corollary 3.** `L = log N`, `N ≥ k²`, `η ≤ 1/2`. Then `G ⊇ K^{(k)}(t)` for every integer
`2 ≤ t ≤ min{√N/e, (L/(2^{k+4}h(η)))^{1/(k−1)}, (σL/(k2^{k+3}))^{1/(k−2)}}`
(for `k = 2` the last term is replaced by `σL ≥ 64`).
The two root bounds are stated in the equivalent division-free form
`2^{k+4} h(η) t^{k−1} ≤ L` and `k 2^{k+3} t^{k−2} ≤ σ L`; the second at `k = 2` is
literally `64 ≤ σL`, and the first correctly reads "no constraint" when `h(η) = 0`. -/
def corollary3 : Prop :=
  ∀ {α : Type u} [DecidableEq α] (k N t : ℕ) (hk : 2 ≤ k)
    (V : Fin k → Finset α) (hV : PairwiseDisjointClasses V) (hN : ∀ i, (V i).card = N)
    (P : Finset (Finset α)) (hP : IsPartiteGraph k V P)
    (G : Finset (Fin k → α)) (hGS : G ⊆ simplices V P)
    (σ η : ℝ) (hσ0 : 0 < σ) (hσ : σ ≤ sigmaDens V P N)
    (hη : etaDefect V P G ≤ η) (hη2 : η ≤ 1 / 2)
    (hNk : k ^ 2 ≤ N) (ht2 : 2 ≤ t) (htN : (t : ℝ) ≤ Real.sqrt N / Real.exp 1)
    (hdef : (2 : ℝ) ^ (k + 4) * hb η * (t : ℝ) ^ (k - 1) ≤ Real.logb 2 N)
    (hsimp : (k : ℝ) * 2 ^ (k + 3) * (t : ℝ) ^ (k - 2) ≤ σ * Real.logb 2 N),
    PartiteContainsK V G t

/-- **Lemma 6.1 (counting embedding lemma), existence part.** `k ≥ 2`, `F` a k-graph on `[f]`,
`f ≥ 1`, `M = C(f,k)`, `ρ ∈ (0,1/2]`, `ε = ρ^M (2f)^{−f}/4`. If `H` is a k-graph on
`n ≥ 2f` vertices with `H` and `H̄` both k-(ε,ρ)-dense, then `H` contains an induced `F`. -/
def lemma61 : Prop :=
  ∀ (k f : ℕ) (hk : 2 ≤ k) (hf : 1 ≤ f) (F : Finset (Finset (Fin f)))
    (hF : IsUniform k F) (ρ : ℝ) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 2)
    {α : Type u} [DecidableEq α] [Fintype α] (H : Finset (Finset α)) (hH : IsUniform k H)
    (hn : 2 * f ≤ Fintype.card α)
    (hdH : IsDense k (ρ ^ (f.choose k) * ((2 * f : ℝ) ^ f)⁻¹ / 4) ρ H)
    (hdHc : IsDense k (ρ ^ (f.choose k) * ((2 * f : ℝ) ^ f)⁻¹ / 4) ρ (compl k H)),
    HasInducedCopy k F H

/-- **Lemma 6.1, counting part:** at least `(ρ^M/2)(n/(2f))^f` labelled induced copies
(injective maps `[f] ↪ V(H)`). -/
def lemma61_count : Prop :=
  ∀ (k f : ℕ) (hk : 2 ≤ k) (hf : 1 ≤ f) (F : Finset (Finset (Fin f)))
    (hF : IsUniform k F) (ρ : ℝ) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 2)
    {α : Type u} [DecidableEq α] [Fintype α] (H : Finset (Finset α)) (hH : IsUniform k H)
    (hn : 2 * f ≤ Fintype.card α)
    (hdH : IsDense k (ρ ^ (f.choose k) * ((2 * f : ℝ) ^ f)⁻¹ / 4) ρ H)
    (hdHc : IsDense k (ρ ^ (f.choose k) * ((2 * f : ℝ) ^ f)⁻¹ / 4) ρ (compl k H)),
    ρ ^ (f.choose k) / 2 * ((Fintype.card α : ℝ) / (2 * f)) ^ f
      ≤ ({φ : Fin f ↪ α | IsInducedCopy k F H φ}.ncard : ℝ)

/-- **Theorem D, main part.** `r ≥ 2`, `F` an r-graph on `f ≥ r` vertices, `M = C(f,r)`.
There is `n_0(F)` such that every induced-`F`-free r-graph `H` on `n ≥ n_0` vertices has `H`
or `H̄` containing `K^{(r)}(t,…,t)` with `t = ⌊(log n)^b⌋`. -/
def theoremD : Prop :=
  ∀ (r f : ℕ) (hr : 2 ≤ r) (hf : r ≤ f) (F : Finset (Finset (Fin f)))
    (hF : IsUniform r F),
    ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → ∀ H : Finset (Finset (Fin n)), IsUniform r H →
      ¬ HasInducedCopy r F H →
        ContainsK r ⌊Real.logb 2 n ^ expB r (f.choose r)⌋₊ H ∨
        ContainsK r ⌊Real.logb 2 n ^ expB r (f.choose r)⌋₊ (compl r H)

/-- **Theorem D, consequence.** There is `t_0(F)` such that for all `t ≥ t_0`,
`log R_{r,F}(t) < (t+1)^{r−1−c}`, phrased as: every `n` admitting a Ramsey witness
satisfies `log n < (t+1)^{r−1−c}` (this is equivalent, and also gives finiteness of
`R_{r,F}(t)`). -/
def theoremD_ramsey : Prop :=
  ∀ (r f : ℕ) (hr : 2 ≤ r) (hf : r ≤ f) (F : Finset (Finset (Fin f)))
    (hF : IsUniform r F),
    ∃ t₀ : ℕ, ∀ t, t₀ ≤ t → ∀ n, RamseyWitness r F t n →
      Real.logb 2 n < ((t : ℝ) + 1) ^ ((r : ℝ) - 1 - saveC r (f.choose r))

/-- Same, with `R_{r,F}(t) = sSup` made explicit (finiteness included, so the `sSup` is
not the junk value). -/
def theoremD_ramseyR : Prop :=
  ∀ (r f : ℕ) (hr : 2 ≤ r) (hf : r ≤ f) (F : Finset (Finset (Fin f)))
    (hF : IsUniform r F),
    ∃ t₀ : ℕ, ∀ t, t₀ ≤ t → BddAbove {n | RamseyWitness r F t n} ∧
      Real.logb 2 (ramseyR r F t) < ((t : ℝ) + 1) ^ ((r : ℝ) - 1 - saveC r (f.choose r))

/-- **Theorem C** (explicit form): for every `r ≥ 2` and every r-graph `F`,
`log R_{r,F}(t) = o(t^{r−1})`: for every `δ > 0` there is `t_0` such that for `t ≥ t_0` every
Ramsey witness size `n` has `log n ≤ δ t^{r−1}`. -/
def theoremC : Prop :=
  ∀ (r f : ℕ) (hr : 2 ≤ r) (F : Finset (Finset (Fin f))) (hF : IsUniform r F)
    (δ : ℝ) (hδ : 0 < δ),
    ∃ t₀ : ℕ, ∀ t, t₀ ≤ t → ∀ n, RamseyWitness r F t n →
      Real.logb 2 n ≤ δ * (t : ℝ) ^ (r - 1)

/-- **Theorem C** (filter form): `R_{r,F}(t)` is eventually finite, and
`log R_{r,F}(t) = o(t^{r−1})` as `t → ∞`. -/
def theoremC_littleO : Prop :=
  ∀ (r f : ℕ) (hr : 2 ≤ r) (F : Finset (Finset (Fin f)))
    (hF : IsUniform r F),
    (∀ᶠ t in atTop, BddAbove {n | RamseyWitness r F t n}) ∧
      (fun t : ℕ => Real.logb 2 (ramseyR r F t)) =o[atTop] (fun t : ℕ => (t : ℝ) ^ (r - 1))

end Spec

end P1
