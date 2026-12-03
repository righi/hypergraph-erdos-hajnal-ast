import Mathlib

/-!
# The Amir–Shapira–Tyomkyn question (arXiv:1805.07781, §1.2)

"The most natural question is if one can extend the results of [6, 16] by showing that
`R_{r,F}(t) ≤ 2^{o(t^{r−1})}` for every `r ≥ 4` (the case `r = 3` was handled in [6, 16])."

where "we define `R_{r,F}(t)` to be the size of the largest induced `F`-free `r`-graph `G`,
so that neither `G` nor `Ḡ` contain a copy of `K^{(r)}_{t,...,t}`."

See `AST/READING.md` for the quotes and all modelling decisions.
-/

namespace ASTA

/-- An `r`-uniform hypergraph (`r`-graph) on vertex type `V`: a set of `r`-element
vertex sets. -/
structure UHypergraph (r : ℕ) (V : Type*) where
  edges : Set (Finset V)
  card_edge : ∀ e ∈ edges, e.card = r

namespace UHypergraph

variable {r : ℕ} {V W : Type*}

/-- Complement `Ḡ`: the `r`-sets that are not edges of `G`. -/
def compl (G : UHypergraph r V) : UHypergraph r V where
  edges := {e | e.card = r ∧ e ∉ G.edges}
  card_edge := fun _ he => he.1

/-- `G` contains a (not necessarily induced) copy of `H`: an injective vertex map sending
every edge of `H` to an edge of `G`. -/
def Contains (G : UHypergraph r V) (H : UHypergraph r W) : Prop :=
  ∃ f : W ↪ V, ∀ e ∈ H.edges, e.map f ∈ G.edges

/-- `G` contains an induced copy of `H`: an injective vertex map such that an `r`-set of
`H` is an edge of `H` iff its image is an edge of `G`. -/
def InducedContains (G : UHypergraph r V) (H : UHypergraph r W) : Prop :=
  ∃ f : W ↪ V, ∀ e : Finset W, e.card = r → (e ∈ H.edges ↔ e.map f ∈ G.edges)

/-- The empty `r`-graph. -/
def empty (r : ℕ) (V : Type*) : UHypergraph r V where
  edges := ∅
  card_edge := fun _ he => he.elim

/-- The complete `r`-graph (all `r`-sets). -/
def complete (r : ℕ) (V : Type*) : UHypergraph r V where
  edges := {e | e.card = r}
  card_edge := fun _ he => he

end UHypergraph

open UHypergraph

/-- `K^{(r)}_{t,...,t}`: the complete `r`-partite `r`-graph with `r` parts of size `t`.
Vertex `(i, j)` is the `j`-th vertex of part `i`; the edges are exactly the transversals
`{(0, g 0), …, (r-1, g (r-1))}`. -/
def completePartite (r t : ℕ) : UHypergraph r (Fin r × Fin t) where
  edges := {e | ∃ g : Fin r → Fin t, e = Finset.univ.image (fun i => (i, g i))}
  card_edge := by
    rintro e ⟨g, rfl⟩
    rw [Finset.card_image_of_injective _ (fun a b h => by simpa using congrArg Prod.fst h)]
    simp

/-- `n` is the order of a witness for `R_{r,F}(t)`: there is an `r`-graph `G` on `n`
(labelled) vertices that is induced `F`-free and such that neither `G` nor `Ḡ` contains a
copy of `K^{(r)}_{t,...,t}`. -/
def IsWitness (r : ℕ) {k : ℕ} (F : UHypergraph r (Fin k)) (t n : ℕ) : Prop :=
  ∃ G : UHypergraph r (Fin n),
    ¬ G.InducedContains F ∧ ¬ G.Contains (completePartite r t) ∧
      ¬ G.compl.Contains (completePartite r t)

/-- `R_{r,F}(t)` as the supremum of witness orders. Only meaningful when `RFinite r F t`
holds (otherwise Lean's `sSup` returns junk `0`); we never use it without that hypothesis. -/
noncomputable def R (r : ℕ) {k : ℕ} (F : UHypergraph r (Fin k)) (t : ℕ) : ℕ :=
  sSup {n | IsWitness r F t n}

/-- The set of witness orders is bounded (so `R r F t` is a genuine maximum-type value). -/
def RFinite (r : ℕ) {k : ℕ} (F : UHypergraph r (Fin k)) (t : ℕ) : Prop :=
  BddAbove {n | IsWitness r F t n}

/-- `R_{r,F}(t) ≤ 2^{o(t^{r-1})}`, phrased via all witnesses (no `sSup`):
for every `ε > 0` there is `T` such that for all `t ≥ T`, every witness has at most
`2^{ε t^{r-1}}` vertices. -/
def SubexpBound (r : ℕ) {k : ℕ} (F : UHypergraph r (Fin k)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ T : ℕ, ∀ t ≥ T, ∀ n, IsWitness r F t n →
    (n : ℝ) ≤ (2 : ℝ) ^ (ε * (t : ℝ) ^ (r - 1))

/-- Same bound phrased via `R` itself, with finiteness of `R` asserted explicitly. -/
def SubexpBoundR (r : ℕ) {k : ℕ} (F : UHypergraph r (Fin k)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ T : ℕ, ∀ t ≥ T,
    RFinite r F t ∧ (R r F t : ℝ) ≤ (2 : ℝ) ^ (ε * (t : ℝ) ^ (r - 1))

/-- Affirmative answer for all uniformities `r ≥ r₀` and all (finite) `r`-graphs `F`. -/
def ASTQuestionFrom (r₀ : ℕ) : Prop :=
  ∀ r ≥ r₀, ∀ k : ℕ, ∀ F : UHypergraph r (Fin k), SubexpBound r F

/-- **The Amir–Shapira–Tyomkyn question** (affirmative answer): for every `r ≥ 4` and every
`r`-graph `F`, `R_{r,F}(t) ≤ 2^{o(t^{r−1})}`. -/
def ASTQuestion : Prop := ASTQuestionFrom 4

/-- Variant including `r = 3` (known by [6,16] according to the paper). -/
def ASTQuestion3 : Prop := ASTQuestionFrom 3

/-- Variant including `r = 2` (graphs). -/
def ASTQuestion2 : Prop := ASTQuestionFrom 2

/-- The `R`-based formulation (finiteness explicit). -/
def ASTQuestionR : Prop :=
  ∀ r ≥ 4, ∀ k : ℕ, ∀ F : UHypergraph r (Fin k), SubexpBoundR r F

/-! ## Equivalence of the two formulations -/

theorem subexpBound_iff_R (r : ℕ) {k : ℕ} (F : UHypergraph r (Fin k)) :
    SubexpBound r F ↔ SubexpBoundR r F := by
  constructor
  · intro h ε hε
    obtain ⟨T, hT⟩ := h ε hε
    refine ⟨T, fun t ht => ?_⟩
    set x : ℝ := (2 : ℝ) ^ (ε * (t : ℝ) ^ (r - 1))
    have hx : 0 ≤ x := by positivity
    have hub : ⌊x⌋₊ ∈ upperBounds {n | IsWitness r F t n} := fun n hn =>
      Nat.le_floor (hT t ht n hn)
    refine ⟨⟨_, hub⟩, ?_⟩
    have : R r F t ≤ ⌊x⌋₊ := csSup_le' hub
    calc (R r F t : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast this
      _ ≤ x := Nat.floor_le hx
  · intro h ε hε
    obtain ⟨T, hT⟩ := h ε hε
    refine ⟨T, fun t ht n hn => ?_⟩
    obtain ⟨hb, hR⟩ := hT t ht
    have : n ≤ R r F t := le_csSup hb hn
    calc (n : ℝ) ≤ R r F t := by exact_mod_cast this
      _ ≤ _ := hR

theorem ASTQuestion_iff_R : ASTQuestion ↔ ASTQuestionR := by
  unfold ASTQuestion ASTQuestionFrom ASTQuestionR
  simp only [subexpBound_iff_R]

theorem ASTQuestion3.toASTQuestion (h : ASTQuestion3) : ASTQuestion :=
  fun r hr => h r (by omega)

theorem ASTQuestion2.toASTQuestion3 (h : ASTQuestion2) : ASTQuestion3 :=
  fun r hr => h r (by omega)

/-! ## Sanity checks (non-vacuity) -/

/-- `K^{(r)}_{t,...,t}` is contained in the complete `r`-graph on its own vertex set. -/
theorem complete_contains_completePartite (r t : ℕ) :
    (complete r (Fin r × Fin t)).Contains (completePartite r t) :=
  ⟨Function.Embedding.refl _, fun e he => by
    simpa [complete] using (completePartite r t).card_edge e he⟩

/-- Containment can fail: the empty `r`-graph contains no `K^{(r)}_{t,...,t}` (`t ≥ 1`). -/
theorem empty_not_contains_completePartite (r t : ℕ) (ht : 1 ≤ t) {V : Type*} :
    ¬ (empty r V).Contains (completePartite r t) := by
  rintro ⟨f, hf⟩
  exact hf _ ⟨fun _ => ⟨0, ht⟩, rfl⟩

/-- Explicit witness: the empty `r`-graph on `r t - 1` vertices is induced-`K^{(r)}_r`-free
(where `K^{(r)}_r` = one edge on `r` vertices) and neither it nor its complement contains
`K^{(r)}_{t,...,t}` (the latter has `r t` vertices). Hence `R_{r,K_r}(t) ≥ r t - 1`. -/
theorem isWitness_empty (r t : ℕ) (hr : 1 ≤ r) (ht : 1 ≤ t) :
    IsWitness r (complete r (Fin r)) t (r * t - 1) := by
  refine ⟨empty r _, ?_, empty_not_contains_completePartite r t ht, ?_⟩
  · rintro ⟨f, hf⟩
    have h := (hf Finset.univ (by simp)).1 (by simp [complete])
    exact h
  · rintro ⟨f, -⟩
    have h := Fintype.card_le_of_embedding f
    simp only [Fintype.card_prod, Fintype.card_fin] at h
    have hpos : 1 ≤ r * t := Nat.mul_pos hr ht
    omega

theorem R_ge (r t : ℕ) (hr : 1 ≤ r) (ht : 1 ≤ t)
    (hfin : RFinite r (complete r (Fin r)) t) :
    r * t - 1 ≤ R r (complete r (Fin r)) t :=
  le_csSup hfin (isWitness_empty r t hr ht)

/-- The statement has real content: the analogous claim for `r = 1` is **false**
(there `t^{r-1} = 1`, but `R_{1,K_1}(t) ≥ t - 1 → ∞`). So the `o(t^{r-1})` bound is not
vacuously satisfiable by the witness definition. -/
theorem not_ASTQuestionFrom_one : ¬ ASTQuestionFrom 1 := by
  intro h
  obtain ⟨T, hT⟩ := h 1 le_rfl 1 (complete 1 (Fin 1)) 1 one_pos
  set t := max T 4
  have hw := hT t (le_max_left _ _) _ (isWitness_empty 1 t le_rfl (by omega))
  have h3 : (3 : ℝ) ≤ ((1 * t - 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 3 ≤ 1 * t - 1)
  have : (2 : ℝ) ^ ((1 : ℝ) * (t : ℝ) ^ (1 - 1)) = 2 := by simp
  linarith

end ASTA
