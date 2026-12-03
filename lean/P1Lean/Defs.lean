import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Set.Card
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Definitions for "An entropy-defect blow-up lemma for hypergraphs" (proof-v3.md)

Modelling conventions (see `STATEMENTS.md` for the full discussion):

* Vertices live in an ambient type `α` (with decidable equality). Vertex classes are
  `V : Fin k → Finset α`, pairwise disjoint.
* A (hyper)graph is a `Finset (Finset α)`; uniformity is a separate predicate.
* A k-partite (k−1)-graph on `(V_1,…,V_k)` is a `Finset (Finset α)` all of whose members are
  transversal (k−1)-sets.
* Simplices are *tuples* `v : Fin k → α` with `v i ∈ V i`, exactly as in §1 of the paper.
* Logarithms are base 2 (`Real.logb 2`), entropy `hb` is in bits.
-/

namespace P1

open Finset

/-- Binary entropy **in bits**: `h(x) = −x log₂ x − (1−x) log₂(1−x)`, `h 0 = h 1 = 0`.
Mathlib's `Real.binEntropy` is in nats, so we divide by `ln 2`. -/
noncomputable def hb (x : ℝ) : ℝ := Real.binEntropy x / Real.log 2

section Partite

variable {α : Type*} [DecidableEq α] {k : ℕ}

/-- The classes `V i` are pairwise disjoint. -/
def PairwiseDisjointClasses (V : Fin k → Finset α) : Prop :=
  Pairwise fun i j => Disjoint (V i) (V j)

/-- A transversal set for `(V_1,…,V_k)`: contained in `⋃ V_i`, at most one vertex in each `V_i`. -/
def IsTransversal (V : Fin k → Finset α) (s : Finset α) : Prop :=
  (∀ x ∈ s, ∃ i, x ∈ V i) ∧ ∀ i, (s ∩ V i).card ≤ 1

/-- `P` is a k-partite (k−1)-graph on `(V_1,…,V_k)`: a set of transversal (k−1)-sets. -/
def IsPartiteGraph (k : ℕ) (V : Fin k → Finset α) (P : Finset (Finset α)) : Prop :=
  ∀ s ∈ P, s.card = k - 1 ∧ IsTransversal V s

/-- `Σ(P)`: tuples `v ∈ V_1 × ⋯ × V_k` such that `{v_ℓ : ℓ ≠ i} ∈ P` for every `i`. -/
def simplices (V : Fin k → Finset α) (P : Finset (Finset α)) : Finset (Fin k → α) :=
  (Fintype.piFinset V).filter fun v => ∀ i : Fin k, (univ.erase i).image v ∈ P

/-- `σ′ = |Σ(P)| / N^k`. -/
noncomputable def sigmaDens (V : Fin k → Finset α) (P : Finset (Finset α)) (N : ℕ) : ℝ :=
  ((simplices V P).card : ℝ) / (N : ℝ) ^ k

/-- `η′ = 1 − |G| / |Σ(P)|`. -/
noncomputable def etaDefect (V : Fin k → Finset α) (P : Finset (Finset α))
    (G : Finset (Fin k → α)) : ℝ :=
  1 - (G.card : ℝ) / ((simplices V P).card : ℝ)

/-- `G ⊇ K^{(k)}(t,…,t)` in the partite sense of §1: there are `U_i ⊆ V_i`, `|U_i| = t`,
with `U_1 × ⋯ × U_k ⊆ G`. -/
def PartiteContainsK (V : Fin k → Finset α) (G : Finset (Fin k → α)) (t : ℕ) : Prop :=
  ∃ U : Fin k → Finset α, (∀ i, U i ⊆ V i ∧ (U i).card = t) ∧ Fintype.piFinset U ⊆ G

end Partite

section Hypergraph

variable {α : Type*} [DecidableEq α]

/-- `H` is an r-graph (every edge has exactly `r` vertices). -/
def IsUniform (r : ℕ) (H : Finset (Finset α)) : Prop := ∀ e ∈ H, e.card = r

variable [Fintype α]

/-- Complement within the r-subsets of `V(H) = α`. -/
def compl (r : ℕ) (H : Finset (Finset α)) : Finset (Finset α) :=
  (univ : Finset α).powersetCard r \ H

/-- `φ : [f] ↪ V(H)` is an induced copy of the r-graph `F` (on `Fin f`) in `H`:
for every r-set `e ⊆ [f]`, `e ∈ F ↔ φ(e) ∈ H`. -/
def IsInducedCopy (r : ℕ) {f : ℕ} (F : Finset (Finset (Fin f))) (H : Finset (Finset α))
    (φ : Fin f ↪ α) : Prop :=
  ∀ e : Finset (Fin f), e.card = r → (e ∈ F ↔ e.map φ ∈ H)

/-- `H` contains an induced copy of `F`. -/
def HasInducedCopy (r : ℕ) {f : ℕ} (F : Finset (Finset (Fin f))) (H : Finset (Finset α)) :
    Prop :=
  ∃ φ : Fin f ↪ α, IsInducedCopy r F H φ

/-- `H ⊇ K^{(r)}(t,…,t)` (not necessarily induced): pairwise disjoint `U_1,…,U_r ⊆ V(H)`,
each of size `t`, such that every transversal r-set `{u_1,…,u_r}` (`u_i ∈ U_i`) is in `H`. -/
def ContainsK (r t : ℕ) (H : Finset (Finset α)) : Prop :=
  ∃ U : Fin r → Finset α, PairwiseDisjointClasses U ∧ (∀ i, (U i).card = t) ∧
    ∀ u ∈ Fintype.piFinset U, univ.image u ∈ H

/-- **k-(ε,ρ)-density** (§6). With `n = |V(H)| = |α|`: for all pairwise disjoint
`V_1,…,V_k ⊆ V(H)` of any sizes and every k-partite (k−1)-graph `P` on them with
`|Σ(P)| ≥ ε n^k`, at least `ρ |Σ(P)|` simplices `v` have `{v_1,…,v_k} ∈ H`. -/
def IsDense (k : ℕ) (ε ρ : ℝ) (H : Finset (Finset α)) : Prop :=
  ∀ V : Fin k → Finset α, PairwiseDisjointClasses V →
    ∀ P : Finset (Finset α), IsPartiteGraph k V P →
      ε * (Fintype.card α : ℝ) ^ k ≤ ((simplices V P).card : ℝ) →
        ρ * ((simplices V P).card : ℝ) ≤
          (((simplices V P).filter fun v => univ.image v ∈ H).card : ℝ)

end Hypergraph

/-- `RamseyWitness r F t n`: some induced-`F`-free r-graph `H` on `n` vertices (WLOG `Fin n`)
has neither `H` nor its complement containing `K^{(r)}(t,…,t)`.
`R_{r,F}(t)` is the largest `n` with `RamseyWitness r F t n`. -/
def RamseyWitness (r : ℕ) {f : ℕ} (F : Finset (Finset (Fin f))) (t n : ℕ) : Prop :=
  ∃ H : Finset (Finset (Fin n)), IsUniform r H ∧ ¬ HasInducedCopy r F H ∧
    ¬ ContainsK r t H ∧ ¬ ContainsK r t (compl r H)

/-- `R_{r,F}(t)` as a supremum in `ℕ`. **Caution**: `sSup` of an unbounded subset of `ℕ` is `0`
in Mathlib, so statements about `ramseyR` must be paired with `BddAbove` of the witness set
(see `Statements.lean`). The primary statements are phrased via `RamseyWitness`. -/
noncomputable def ramseyR (r : ℕ) {f : ℕ} (F : Finset (Finset (Fin f))) (t : ℕ) : ℕ :=
  sSup {n | RamseyWitness r F t n}

/-- `β(k,K) = max{x ∈ [0,1/2] : h(x) ≤ 2^{−(2k+3)} K^{−(k−1)}}` (Theorem B). The set contains
`0` and is bounded by `1/2`, and closed (h continuous), so the `sSup` is the max. -/
noncomputable def betaB (k : ℕ) (K : ℝ) : ℝ :=
  sSup {x : ℝ | 0 ≤ x ∧ x ≤ 1 / 2 ∧ hb x ≤ (2 : ℝ) ^ (-(2 * (k : ℝ) + 3)) * K ^ (-((k : ℝ) - 1))}

/-! ### Sanity checks against vacuous definitions -/

section Sanity

open Finset

/-- `hb` is in bits: `h(1/2) = 1`. -/
example : hb (1 / 2) = 1 := by
  rw [one_div, hb, Real.binEntropy_two_inv, div_self (Real.log_pos one_lt_two).ne']

/-- The full product `V_1 × ⋯ × V_k` contains `K(t,…,t)` when `t ≤ |V_i|`. -/
example {α : Type*} [DecidableEq α] {k : ℕ} (V : Fin k → Finset α) (t : ℕ)
    (ht : ∀ i, t ≤ (V i).card) : PartiteContainsK V (Fintype.piFinset V) t := by
  choose U hU hc using fun i => Finset.exists_subset_card_eq (ht i)
  exact ⟨U, fun i => ⟨hU i, hc i⟩, Fintype.piFinset_subset U V hU⟩

/-- `PartiteContainsK` is not trivially true: the empty `G` does not contain `K(1,…,1)`. -/
example {α : Type*} [DecidableEq α] {k : ℕ} (V : Fin k → Finset α) :
    ¬ PartiteContainsK V (∅ : Finset (Fin k → α)) 1 := by
  rintro ⟨U, hU, hsub⟩
  have : ∀ i, (U i).Nonempty := fun i => Finset.card_pos.mp (by rw [(hU i).2]; norm_num)
  choose u hu using this
  exact Finset.notMem_empty u (hsub (Fintype.mem_piFinset.mpr hu))

/-- `ContainsK` is not trivially true: the empty r-graph has no `K^{(r)}(t,…,t)` for
`r, t ≥ 1`. -/
example {α : Type*} [DecidableEq α] (r t : ℕ) (ht : 1 ≤ t) :
    ¬ ContainsK r t (∅ : Finset (Finset α)) := by
  rintro ⟨U, -, hU, hsub⟩
  have : ∀ i, (U i).Nonempty := fun i => Finset.card_pos.mp (by rw [hU i]; omega)
  choose u hu using this
  exact Finset.notMem_empty _ (hsub u (Fintype.mem_piFinset.mpr hu))

/-- The empty 2-graph on `Fin 2` is **not** 2-(1/4, ρ)-dense for any `ρ > 0`: the polyad
`P = {{0},{1}}` on `V_0 = {0}, V_1 = {1}` has one simplex, `1 ≥ (1/4)·2²`. -/
example (ρ : ℝ) (hρ : 0 < ρ) : ¬ IsDense 2 (1 / 4) ρ (∅ : Finset (Finset (Fin 2))) := by
  intro h
  have hV : PairwiseDisjointClasses (![{0}, {1}] : Fin 2 → Finset (Fin 2)) := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
  have hP : IsPartiteGraph 2 ![{0}, {1}] ({{0}, {1}} : Finset (Finset (Fin 2))) := by
    unfold IsPartiteGraph IsTransversal; decide
  have hS : simplices (![{0}, {1}] : Fin 2 → Finset (Fin 2)) {{0}, {1}} = {![0, 1]} := by
    decide
  have := h _ hV _ hP (by rw [hS]; norm_num)
  rw [hS] at this
  simp at this
  linarith

/-- The density hypothesis is satisfiable: the complete k-graph on `α` is k-(ε,ρ)-dense for
every `ε` and every `ρ ≤ 1` (every simplex is a genuine k-set because the classes are disjoint). -/
example {α : Type*} [DecidableEq α] [Fintype α] (k : ℕ) (ε ρ : ℝ) (hρ : ρ ≤ 1) :
    IsDense k ε ρ ((univ : Finset α).powersetCard k) := by
  intro V hV P _ _
  have hfil : ((simplices V P).filter fun v => univ.image v ∈ (univ : Finset α).powersetCard k)
      = simplices V P := by
    apply Finset.filter_true_of_mem
    intro v hv
    have hvV : ∀ i, v i ∈ V i := by
      intro i; exact Fintype.mem_piFinset.mp (Finset.mem_filter.mp hv).1 i
    have hinj : Function.Injective v := by
      intro i j hij
      by_contra hne
      exact Finset.disjoint_left.mp (hV hne) (hvV i) (hij ▸ hvV j)
    simp [Finset.mem_powersetCard, Finset.card_image_of_injective _ hinj]
  rw [hfil]
  nlinarith [(Nat.cast_nonneg (simplices V P).card : (0:ℝ) ≤ _)]

/-- Witnesses exist trivially for `n < min t f` (so `RamseyWitness` is not empty-by-definition,
and `R_{r,F}(t) ≥ min t f − 1`). -/
example (r t f n : ℕ) (F : Finset (Finset (Fin f))) (hr : 1 ≤ r) (hnt : n < t) (hnf : n < f) :
    RamseyWitness r F t n := by
  refine ⟨∅, by simp [IsUniform], ?_, ?_, ?_⟩
  · rintro ⟨φ, -⟩
    have := Fintype.card_le_of_embedding φ
    simp at this; omega
  all_goals
    rintro ⟨U, -, hU, -⟩
    have h1 := hU ⟨0, hr⟩
    have h2 := Finset.card_le_univ (U ⟨0, hr⟩)
    simp at h2; omega

end Sanity

end P1
