import Mathlib

/-!
# An independent, Mathlib-only statement of Theorem D, part (D-v2)

Written a second time from the manuscript's definitions (§1.1, after Amir–Shapira–Tyomkyn),
using **no** `P1` definition: own notions of r-graph, complement, induced copy, copy of
`K^{(r)}(t,…,t)`, Ramsey witness and `R_{r,F}(t)`.

Modelling choices (deliberately different from `P1Lean/Defs.lean` where a choice exists):
* an r-graph on a finite vertex type `V` is a `Set (Finset V)` all of whose members have `r`
  elements (P1 uses `Finset (Finset α)`);
* "on `n` vertices" means: on **any** finite type `V` with `Fintype.card V = n`
  (P1 fixes `V = Fin n`);
* an induced copy of `F` is an injective **function** `Fin f → V` (P1: an embedding `↪`), with
  images formed by `Finset.image` (P1: `Finset.map`);
* "`G` contains `K^{(r)}(t,…,t)`" is the subgraph-embedding definition: an injective map
  `φ : Fin r × Fin t → V` such that, for every choice `g : Fin r → Fin t` of one vertex in each
  part, the transversal `{φ(0,g 0), …, φ(r−1,g(r−1))}` is an edge (P1: pairwise disjoint parts
  `U_i` of size `t` and every transversal tuple an edge);
* the complement is taken within the `r`-subsets of `V`.

The statement `TheoremDv2` is the explicit log bound of part (D-v2), phrased over witnesses
(as in the manuscript). `P1Lean/BridgeV2.lean` proves `TheoremDv2 ↔ P1.Spec.theoremDv2_ramsey`.
-/

namespace ASTv2Indep

variable {V : Type} [DecidableEq V]

/-- `E` is an r-graph: every edge has exactly `r` vertices. -/
def IsRGraph (r : ℕ) {W : Type} (E : Set (Finset W)) : Prop := ∀ e ∈ E, e.card = r

/-- The complement of an r-graph within the r-subsets of `V`. -/
def complement (r : ℕ) (E : Set (Finset V)) : Set (Finset V) := {e | e.card = r ∧ e ∉ E}

/-- `E` contains an induced copy of the r-graph `F` on `[f]`. -/
def InducedCopy (r : ℕ) {f : ℕ} (F : Set (Finset (Fin f))) (E : Set (Finset V)) : Prop :=
  ∃ φ : Fin f → V, Function.Injective φ ∧
    ∀ e : Finset (Fin f), e.card = r → (e ∈ F ↔ e.image φ ∈ E)

/-- `E` contains (as a not necessarily induced subgraph) a copy of `K^{(r)}(t,…,t)`, the
complete r-partite r-graph with parts `{i} × Fin t`, `i < r`. -/
def ContainsBlowup (r t : ℕ) (E : Set (Finset V)) : Prop :=
  ∃ φ : Fin r × Fin t → V, Function.Injective φ ∧
    ∀ g : Fin r → Fin t, Finset.univ.image (fun i => φ (i, g i)) ∈ E

/-- `n` is the order of a witness for `R_{r,F}(t)`: some induced-`F`-free r-graph on `n`
vertices such that neither it nor its complement contains `K^{(r)}(t,…,t)`. -/
def IsWitness (r : ℕ) {f : ℕ} (F : Set (Finset (Fin f))) (t n : ℕ) : Prop :=
  ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W), Fintype.card W = n ∧
    ∃ E : Set (Finset W), IsRGraph r E ∧ ¬ InducedCopy r F E ∧
      ¬ ContainsBlowup r t E ∧ ¬ ContainsBlowup r t (complement r E)

/-- `R_{r,F}(t)`: the largest witness order (meaningful only when the set is bounded). -/
noncomputable def R (r : ℕ) {f : ℕ} (F : Set (Finset (Fin f))) (t : ℕ) : ℕ :=
  sSup {n | IsWitness r F t n}

/-- **Theorem D, part (D-v2), independent statement.** For all `r ≥ 2`, `f ≥ r`, every r-graph `F` on
`[f]`, `M = C(f,r)`, every integer `t ≥ 2` with `t·log₂ t ≥ 2^{M+1}` and every witness order
`n`: `log₂ n < K·t^{r−1−1/(M+1)}·(log₂ t)^{M/(M+1)}` with `K = r·2^{r+5}·(2f)^f`. -/
def TheoremDv2 : Prop :=
  ∀ (r f : ℕ), 2 ≤ r → r ≤ f → ∀ F : Set (Finset (Fin f)), IsRGraph r F →
    ∀ t : ℕ, 2 ≤ t → (2 : ℝ) ^ (Nat.choose f r + 1) ≤ (t : ℝ) * Real.logb 2 (t : ℝ) →
      ∀ n : ℕ, IsWitness r F t n →
        Real.logb 2 (n : ℝ) <
          (r : ℝ) * 2 ^ (r + 5) * (2 * (f : ℝ)) ^ f *
            ((t : ℝ) ^ ((r : ℝ) - 1 - 1 / ((Nat.choose f r : ℝ) + 1)) *
              Real.logb 2 (t : ℝ) ^ ((Nat.choose f r : ℝ) / ((Nat.choose f r : ℝ) + 1)))

/-- The same, in terms of `R_{r,F}(t)`, with finiteness asserted. -/
def TheoremDv2R : Prop :=
  ∀ (r f : ℕ), 2 ≤ r → r ≤ f → ∀ F : Set (Finset (Fin f)), IsRGraph r F →
    ∀ t : ℕ, 2 ≤ t → (2 : ℝ) ^ (Nat.choose f r + 1) ≤ (t : ℝ) * Real.logb 2 (t : ℝ) →
      BddAbove {n | IsWitness r F t n} ∧
        Real.logb 2 (R r F t : ℝ) <
          (r : ℝ) * 2 ^ (r + 5) * (2 * (f : ℝ)) ^ f *
            ((t : ℝ) ^ ((r : ℝ) - 1 - 1 / ((Nat.choose f r : ℝ) + 1)) *
              Real.logb 2 (t : ℝ) ^ ((Nat.choose f r : ℝ) / ((Nat.choose f r : ℝ) + 1)))

/-! ### Sanity checks (against vacuity of the definitions) -/

/-- The empty r-graph contains no `K^{(r)}(1,…,1)`. -/
example (r : ℕ) : ¬ ContainsBlowup (V := V) r 1 ∅ := by
  rintro ⟨φ, -, h⟩
  exact h (fun _ => ⟨0, by norm_num⟩)

/-- The complete r-graph on `Fin r × Fin t` contains `K^{(r)}(t,…,t)` (identity map). -/
example (r t : ℕ) : ContainsBlowup r t {e : Finset (Fin r × Fin t) | e.card = r} := by
  refine ⟨id, Function.injective_id, fun g => ?_⟩
  show (Finset.univ.image fun i => (i, g i)).card = r
  rw [Finset.card_image_of_injective _ (fun a b h => by simpa using congrArg Prod.fst h)]
  simp

/-- Small orders are witnesses (so `IsWitness` is not empty by definition). -/
example (r f t n : ℕ) (F : Set (Finset (Fin f))) (hr : 1 ≤ r) (hnf : n < f) (hnt : n < t) :
    IsWitness r F t n := by
  refine ⟨Fin n, inferInstance, inferInstance, Fintype.card_fin n, ∅, fun _ h => h.elim,
    ?_, ?_, ?_⟩
  · rintro ⟨φ, hφ, -⟩
    have := Fintype.card_le_of_injective φ hφ
    simp at this; omega
  all_goals
    rintro ⟨φ, hφ, -⟩
    have := Fintype.card_le_of_injective φ hφ
    simp at this
    nlinarith

end ASTv2Indep
