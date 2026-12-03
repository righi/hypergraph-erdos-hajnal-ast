/-
Formalization of the open question of
  M. Amir, A. Shapira, M. Tyomkyn, "Two Erdős–Hajnal-type theorems in hypergraphs",
  arXiv:1805.07781 (JCTB), end of §1.2:

  "The most natural question is if one can extend the results of [6, 16] by showing that
   R_{r,F}(t) ≤ 2^{o(t^{r−1})} for every r ≥ 4 (the case r = 3 was handled in [6, 16])."

where (§1.2) "we define R_{r,F}(t) to be the size of the largest induced F-free r-graph G,
so that neither G nor \bar G contain a copy of K^{(r)}_{t,...,t}."

See `AST/READING.md` for quotes and modelling decisions.
-/
import Mathlib

namespace ASTB

open Asymptotics Filter

/-! ## r-uniform hypergraphs -/

/-- An `r`-uniform hypergraph (an "`r`-graph") on vertex type `V`: a set of `r`-element
vertex subsets (the edges). -/
@[ext]
structure UHypergraph (r : ℕ) (V : Type*) where
  edges : Set (Finset V)
  card_eq : ∀ e ∈ edges, e.card = r

namespace UHypergraph

variable {r : ℕ} {V W : Type*}

/-- The complement `\bar G`: the `r`-sets that are not edges of `G`. -/
def compl (G : UHypergraph r V) : UHypergraph r V where
  edges := {e | e.card = r ∧ e ∉ G.edges}
  card_eq := fun _ he => he.1

/-- The empty `r`-graph on `V`. -/
def empty (r : ℕ) (V : Type*) : UHypergraph r V where
  edges := ∅
  card_eq := fun _ he => he.elim

/-- The complete `r`-graph on `V` (all `r`-subsets are edges). -/
def complete (r : ℕ) (V : Type*) : UHypergraph r V where
  edges := {e | e.card = r}
  card_eq := fun _ he => he

/-- `G` contains an *induced copy* of `F`: an injective vertex map `f` such that an `r`-set `e`
of vertices of `F` is an edge of `F` iff its image is an edge of `G`.
(Non-`r`-sets are never edges on either side, so quantifying over all finsets is harmless.) -/
def ContainsInduced [DecidableEq V] (G : UHypergraph r V) (F : UHypergraph r W) : Prop :=
  ∃ f : W ↪ V, ∀ e : Finset W, e ∈ F.edges ↔ e.map f ∈ G.edges

/-- `G` is induced `F`-free. -/
def InducedFree [DecidableEq V] (G : UHypergraph r V) (F : UHypergraph r W) : Prop :=
  ¬ G.ContainsInduced F

/-- `G` contains a copy (as a not-necessarily-induced subgraph) of the complete `r`-partite
`r`-graph `K^{(r)}_{t,…,t}`: there are `r` pairwise disjoint vertex sets `Q 0, …, Q (r-1)`, each of
size `t`, such that every `r`-set meeting each `Q i` in exactly one vertex (i.e. the image of a
choice function `x` with `x i ∈ Q i`) is an edge of `G`. -/
def ContainsKPartite [DecidableEq V] (G : UHypergraph r V) (t : ℕ) : Prop :=
  ∃ Q : Fin r → Finset V,
    (∀ i, (Q i).card = t) ∧
    (Pairwise fun i j => Disjoint (Q i) (Q j)) ∧
    ∀ x : Fin r → V, (∀ i, x i ∈ Q i) → Finset.univ.image x ∈ G.edges

@[simp] lemma mem_compl_edges (G : UHypergraph r V) (e : Finset V) :
    e ∈ G.compl.edges ↔ e.card = r ∧ e ∉ G.edges := Iff.rfl

end UHypergraph

open UHypergraph

/-! ## The function `R_{r,F}(t)` -/

/-- `G` (on `n` labelled vertices) is *admissible* for `R_{r,F}(t)`: `G` is induced `F`-free and
neither `G` nor its complement contains a copy of `K^{(r)}_{t,…,t}`. -/
def Admissible {r k n : ℕ} (F : UHypergraph r (Fin k)) (t : ℕ) (G : UHypergraph r (Fin n)) :
    Prop :=
  G.InducedFree F ∧ ¬ G.ContainsKPartite t ∧ ¬ G.compl.ContainsKPartite t

/-- "`R_{r,F}(t) ≤ m`", as a predicate (no finiteness assumption hidden):
every admissible `r`-graph has at most `m` vertices. -/
def RLe (r : ℕ) {k : ℕ} (F : UHypergraph r (Fin k)) (t : ℕ) (m : ℕ) : Prop :=
  ∀ n (G : UHypergraph r (Fin n)), Admissible F t G → n ≤ m

/-- "`R_{r,F}(t) ≤ B`" for a real bound `B`. -/
def RLeReal (r : ℕ) {k : ℕ} (F : UHypergraph r (Fin k)) (t : ℕ) (B : ℝ) : Prop :=
  ∀ n (G : UHypergraph r (Fin n)), Admissible F t G → (n : ℝ) ≤ B

/-- `R_{r,F}(t) ∈ ℕ∞`: the supremum of the vertex counts of admissible `r`-graphs
("the size of the largest induced F-free r-graph G so that neither G nor \bar G contain a copy of
K^{(r)}_{t,…,t}"). It is `⊤` if admissible graphs of unbounded size exist, and `0` if no admissible
graph exists (e.g. `t = 0`). -/
noncomputable def R (r : ℕ) {k : ℕ} (F : UHypergraph r (Fin k)) (t : ℕ) : ℕ∞ :=
  ⨆ (n : ℕ) (_ : ∃ G : UHypergraph r (Fin n), Admissible F t G), (n : ℕ∞)

/-! ## The question -/

/-- The affirmative answer for a fixed uniformity `r`:
for every (finite) `r`-graph `F`, `R_{r,F}(t) ≤ 2^{o(t^{r-1})}`, made precise as
`∀ ε > 0, ∀ᶠ t, R_{r,F}(t) ≤ 2^{ε t^{r-1}}`. -/
def ASTQuestion_r (r : ℕ) : Prop :=
  ∀ (k : ℕ) (F : UHypergraph r (Fin k)), ∀ ε : ℝ, 0 < ε →
    ∃ t₀ : ℕ, ∀ t ≥ t₀, RLeReal r F t ((2 : ℝ) ^ (ε * (t : ℝ) ^ (r - 1)))

/-- **The Amir–Shapira–Tyomkyn question (affirmative answer).** For every `r ≥ 4` and every
`r`-graph `F`, `R_{r,F}(t) ≤ 2^{o(t^{r−1})}`. -/
def ASTQuestion : Prop :=
  ∀ r : ℕ, 4 ≤ r → ASTQuestion_r r

/-- Same statement with `R` valued in `ℕ∞` (proved equivalent below). -/
def ASTQuestion_r_ENat (r : ℕ) : Prop :=
  ∀ (k : ℕ) (F : UHypergraph r (Fin k)), ∀ ε : ℝ, 0 < ε →
    ∀ᶠ t : ℕ in atTop, ∃ m : ℕ, R r F t ≤ m ∧ (m : ℝ) ≤ (2 : ℝ) ^ (ε * (t : ℝ) ^ (r - 1))

/-- Same statement with an explicit little-o exponent:
`R_{r,F}(t) ≤ 2^{g(t)}` eventually, for some `g = o(t^{r-1})`. -/
def ASTQuestion_r_littleO (r : ℕ) : Prop :=
  ∀ (k : ℕ) (F : UHypergraph r (Fin k)), ∃ g : ℕ → ℝ,
    g =o[atTop] (fun t : ℕ => (t : ℝ) ^ (r - 1)) ∧
    ∀ᶠ t : ℕ in atTop, RLeReal r F t ((2 : ℝ) ^ g t)

/-- General-`r` version (all `r ≥ 2`; includes the known cases `r = 2` (graphs) and `r = 3`). -/
def ASTQuestion_all : Prop := ∀ r : ℕ, 2 ≤ r → ASTQuestion_r r

/-- The case the authors say is handled by [6, 16] (Conlon–Fox–Sudakov, Rödl–Schacht). Stated only,
not proved here. -/
def ASTKnown_r3 : Prop := ASTQuestion_r 3

/-- Cited upper bound (1): `R_{r,F}(t) ≤ 2^{O(t^{r-1})}`. Stated only. -/
def Bound1 (r : ℕ) : Prop :=
  ∀ (k : ℕ) (F : UHypergraph r (Fin k)), ∃ C : ℝ, ∃ t₀ : ℕ, ∀ t ≥ t₀,
    RLeReal r F t ((2 : ℝ) ^ (C * (t : ℝ) ^ (r - 1)))

/-- Cited lower bound (2): some `r`-graph `F` has `R_{r,F}(t) ≥ 2^{Ω(t^{r-2})}`. Stated only. -/
def Bound2 (r : ℕ) : Prop :=
  ∃ (k : ℕ) (F : UHypergraph r (Fin k)), ∃ c : ℝ, 0 < c ∧ ∃ t₀ : ℕ, ∀ t ≥ t₀,
    ∃ n : ℕ, (2 : ℝ) ^ (c * (t : ℝ) ^ (r - 2)) ≤ n ∧ ∃ G : UHypergraph r (Fin n), Admissible F t G

/-! ## Basic API and sanity lemmas -/

section Sanity

variable {r k : ℕ}

@[simp] lemma compl_compl {V : Type*} (G : UHypergraph r V) : G.compl.compl = G := by
  ext e
  simp only [mem_compl_edges, not_and, not_not]
  constructor
  · rintro ⟨h1, h2⟩; exact h2 h1
  · intro h; exact ⟨G.card_eq e h, fun _ => h⟩

/-- `G` contains `F` induced iff `\bar G` contains `\bar F` induced. -/
lemma containsInduced_compl {V W : Type*} [DecidableEq V] (G : UHypergraph r V)
    (F : UHypergraph r W) : G.compl.ContainsInduced F.compl ↔ G.ContainsInduced F := by
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨f, fun e => ?_⟩
    have := hf e
    simp only [mem_compl_edges, Finset.card_map] at this
    by_cases he : e.card = r
    · exact not_iff_not.mp (by simpa [he] using this)
    · constructor
      · intro h; exact absurd (F.card_eq e h) he
      · intro h; exact absurd (by simpa using G.card_eq _ h) he
  · rintro ⟨f, hf⟩
    refine ⟨f, fun e => ?_⟩
    simp only [mem_compl_edges, Finset.card_map, hf e]

/-- Every `r`-graph contains an induced copy of itself, so induced `F`-freeness is not trivial. -/
lemma containsInduced_self {V : Type*} [DecidableEq V] (G : UHypergraph r V) :
    G.ContainsInduced G :=
  ⟨Function.Embedding.refl V, fun e => by simp⟩

/-- For `r ≥ 1`, every `r`-graph contains `K^{(r)}_{0,…,0}`; hence `R_{r,F}(0) = 0`. -/
lemma containsKPartite_zero {V : Type*} [DecidableEq V] (hr : 1 ≤ r) (G : UHypergraph r V) :
    G.ContainsKPartite 0 := by
  refine ⟨fun _ => ∅, fun _ => rfl, fun _ _ _ => disjoint_bot_left, fun x hx => ?_⟩
  exact absurd (hx ⟨0, hr⟩) (by simp)

/-- The complete `r`-graph on `Fin r` contains `K^{(r)}_{1,…,1}` (a single edge):
`ContainsKPartite` is satisfiable. -/
lemma complete_containsKPartite_one : (complete r (Fin r)).ContainsKPartite 1 := by
  refine ⟨fun i => {i}, fun _ => rfl, fun i j hij => ?_, fun x hx => ?_⟩
  · simpa using hij
  · have hx' : x = id := funext fun i => by simpa using hx i
    subst hx'
    simp [complete]

/-- The empty `r`-graph never contains `K^{(r)}_{t,…,t}` for `t ≥ 1`:
`ContainsKPartite` is not trivially true. -/
lemma empty_not_containsKPartite {V : Type*} [DecidableEq V] {t : ℕ} (ht : 1 ≤ t) :
    ¬ (empty r V).ContainsKPartite t := by
  rintro ⟨Q, hQ, -, hx⟩
  have hne : ∀ i, (Q i).Nonempty := fun i => Finset.card_pos.mp (by rw [hQ i]; omega)
  choose x hxQ using hne
  exact (hx x hxQ : _ ∈ (∅ : Set (Finset V)))

/-- On one vertex, for `r ≥ 2` and `t ≥ 1`, no `r`-graph (nor its complement) contains
`K^{(r)}_{t,…,t}` (two disjoint nonempty parts are impossible). -/
lemma fin_one_not_containsKPartite {t : ℕ} (hr : 2 ≤ r) (ht : 1 ≤ t)
    (G : UHypergraph r (Fin 1)) : ¬ G.ContainsKPartite t := by
  rintro ⟨Q, hQ, hdisj, -⟩
  have h0 : (Q ⟨0, by omega⟩).Nonempty := Finset.card_pos.mp (by rw [hQ]; omega)
  have h1 : (Q ⟨1, by omega⟩).Nonempty := Finset.card_pos.mp (by rw [hQ]; omega)
  obtain ⟨a, ha⟩ := h0
  obtain ⟨b, hb⟩ := h1
  have hab : a = b := Subsingleton.elim a b
  subst hab
  have hne : (⟨0, by omega⟩ : Fin r) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  exact Finset.disjoint_left.mp (hdisj hne) ha hb

/-- **Non-vacuity of `Admissible` / `R`:** for `r ≥ 2`, `t ≥ 1` and any `F` with at least two
vertices, the empty `r`-graph on one vertex is admissible, so `R_{r,F}(t) ≥ 1`. -/
lemma admissible_fin_one {t : ℕ} (hr : 2 ≤ r) (ht : 1 ≤ t) (hk : 2 ≤ k)
    (F : UHypergraph r (Fin k)) : Admissible F t (empty r (Fin 1)) := by
  refine ⟨?_, fin_one_not_containsKPartite hr ht _, fin_one_not_containsKPartite hr ht _⟩
  rintro ⟨f, -⟩
  have := Fintype.card_le_of_embedding f
  simp at this
  omega

lemma one_le_R {t : ℕ} (hr : 2 ≤ r) (ht : 1 ≤ t) (hk : 2 ≤ k) (F : UHypergraph r (Fin k)) :
    1 ≤ R r F t :=
  le_iSup₂_of_le (f := fun (n : ℕ) (_ : ∃ G : UHypergraph r (Fin n), Admissible F t G) =>
    (n : ℕ∞)) 1 ⟨_, admissible_fin_one hr ht hk F⟩ (by simp)

/-- Non-vacuity of the bound predicate: `R_{r,F}(t) ≤ B` genuinely fails for `B < 1`
(when `r ≥ 2`, `t ≥ 1`, `|V(F)| ≥ 2`). -/
lemma not_rLeReal_of_lt_one {t : ℕ} {B : ℝ} (hr : 2 ≤ r) (ht : 1 ≤ t) (hk : 2 ≤ k)
    (F : UHypergraph r (Fin k)) (hB : B < 1) : ¬ RLeReal r F t B := fun h => by
  have := h 1 _ (admissible_fin_one hr ht hk F)
  push_cast at this
  linarith

/-- `R_{r,F}(0) = 0` (no graph avoids `K_{0,…,0}`). -/
lemma R_zero (hr : 1 ≤ r) (F : UHypergraph r (Fin k)) : R r F 0 = 0 := by
  simp only [R, ENat.iSup_eq_zero, Nat.cast_eq_zero]
  rintro n ⟨G, -, hG, -⟩
  exact absurd (containsKPartite_zero hr G) hG

/-- The predicate `RLe` really expresses `R_{r,F}(t) ≤ m` in `ℕ∞`. -/
lemma R_le_iff (F : UHypergraph r (Fin k)) (t m : ℕ) : R r F t ≤ m ↔ RLe r F t m := by
  simp only [R, iSup_le_iff, RLe]
  constructor
  · intro h n G hG; exact_mod_cast h n ⟨G, hG⟩
  · rintro h n ⟨G, hG⟩; exact_mod_cast h n G hG

lemma rLeReal_iff (F : UHypergraph r (Fin k)) (t : ℕ) {B : ℝ} (hB : 0 ≤ B) :
    RLeReal r F t B ↔ R r F t ≤ (⌊B⌋₊ : ℕ) := by
  rw [R_le_iff]
  simp only [RLeReal, RLe]
  refine forall₂_congr fun n G => imp_congr_right fun _ => ?_
  exact (Nat.le_floor_iff hB).symm

/-- The `ε`-formulation agrees with the `ℕ∞`-valued formulation. -/
lemma ASTQuestion_r_iff_ENat (r : ℕ) : ASTQuestion_r r ↔ ASTQuestion_r_ENat r := by
  have hpos : ∀ (ε : ℝ) (t : ℕ), 0 ≤ (2 : ℝ) ^ (ε * (t : ℝ) ^ (r - 1)) :=
    fun _ _ => Real.rpow_nonneg (by norm_num) _
  constructor
  · intro h k F ε hε
    obtain ⟨t₀, ht⟩ := h k F ε hε
    filter_upwards [eventually_ge_atTop t₀] with t htt
    refine ⟨_, (rLeReal_iff F t (hpos ε t)).1 (ht t htt), Nat.floor_le (hpos ε t)⟩
  · intro h k F ε hε
    obtain ⟨t₀, ht⟩ := eventually_atTop.1 (h k F ε hε)
    refine ⟨t₀, fun t htt => ?_⟩
    obtain ⟨m, hm, hmB⟩ := ht t htt
    intro n G hG
    have := (R_le_iff F t m).1 hm n G hG
    exact le_trans (by exact_mod_cast this) hmB

/-- The `ε`-formulation agrees with the explicit little-o formulation. -/
lemma ASTQuestion_r_iff_littleO (r : ℕ) : ASTQuestion_r r ↔ ASTQuestion_r_littleO r := by
  constructor
  · intro h k F
    -- g t := log₂ (max 1 R(t)) (R finite eventually, by the ε = 1 case)
    let g : ℕ → ℝ := fun t => Real.logb 2 (max 1 ((R r F t).toNat : ℝ))
    have hg0 : ∀ t, 0 ≤ g t := fun t =>
      Real.logb_nonneg (by norm_num) (le_max_left _ _)
    have hfin : ∀ ε : ℝ, 0 < ε → ∀ᶠ t : ℕ in atTop,
        g t ≤ ε * (t : ℝ) ^ (r - 1) ∧ RLeReal r F t ((2 : ℝ) ^ g t) := by
      intro ε hε
      obtain ⟨t₀, ht⟩ := h k F ε hε
      filter_upwards [eventually_ge_atTop t₀] with t htt
      have hB : 0 ≤ (2 : ℝ) ^ (ε * (t : ℝ) ^ (r - 1)) := Real.rpow_nonneg (by norm_num) _
      have hR := (rLeReal_iff F t hB).1 (ht t htt)
      have hRne : R r F t ≠ ⊤ := ne_top_of_le_ne_top (by simp) hR
      have hRm : ((R r F t).toNat : ℝ) ≤ (2 : ℝ) ^ (ε * (t : ℝ) ^ (r - 1)) := by
        have : (R r F t).toNat ≤ ⌊(2 : ℝ) ^ (ε * (t : ℝ) ^ (r - 1))⌋₊ := by
          rw [← ENat.natCast_le_natCast, ENat.natCast_toNat hRne]; exact hR
        exact le_trans (by exact_mod_cast this) (Nat.floor_le hB)
      have hmax : max 1 ((R r F t).toNat : ℝ) ≤ (2 : ℝ) ^ (ε * (t : ℝ) ^ (r - 1)) :=
        max_le (Real.one_le_rpow (by norm_num) (by positivity)) hRm
      have h2g : (2 : ℝ) ^ g t = max 1 ((R r F t).toNat : ℝ) :=
        Real.rpow_logb (by norm_num) (by norm_num) (by positivity)
      refine ⟨?_, ?_⟩
      · rw [← Real.logb_rpow (b := 2) (x := ε * (t : ℝ) ^ (r - 1)) (by norm_num) (by norm_num)]
        exact Real.logb_le_logb_of_le (by norm_num) (by positivity) hmax
      · intro n G hG
        rw [h2g]
        have h1 : (n : ℕ∞) ≤ R r F t :=
          le_iSup₂_of_le (f := fun (n : ℕ) (_ : ∃ G : UHypergraph r (Fin n), Admissible F t G) =>
            (n : ℕ∞)) n ⟨G, hG⟩ le_rfl
        have h2 : n ≤ (R r F t).toNat := by
          rw [← ENat.natCast_le_natCast, ENat.natCast_toNat hRne]; exact h1
        exact le_trans (by exact_mod_cast h2) (le_max_right _ _)
    refine ⟨g, ?_, (hfin 1 one_pos).mono fun t ht => ht.2⟩
    rw [isLittleO_iff]
    intro ε hε
    filter_upwards [hfin ε hε] with t ht
    rw [Real.norm_of_nonneg (hg0 t), Real.norm_of_nonneg (by positivity)]
    exact ht.1
  · intro h k F ε hε
    obtain ⟨g, hg, hR⟩ := h k F
    have h1 := (isLittleO_iff.1 hg) hε
    obtain ⟨t₀, ht⟩ := eventually_atTop.1 (h1.and hR)
    refine ⟨t₀, fun t htt n G hG => ?_⟩
    obtain ⟨hgt, hRt⟩ := ht t htt
    have hgle : g t ≤ ε * (t : ℝ) ^ (r - 1) := by
      have := le_abs_self (g t)
      rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)] at hgt
      linarith
    exact le_trans (hRt n G hG) (Real.rpow_le_rpow_of_exponent_le (by norm_num) hgle)

end Sanity

end ASTB
