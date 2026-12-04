import P1Lean.FinalV2
import P1Lean.AST
import P1Lean.IndependentV2.Statement

/-!
# Statement-fidelity bridge for Theorem D, part (D-v2), and self-contained top-level forms

* `ASTv2Indep.TheoremDv2` (`IndependentV2/Statement.lean`, Mathlib only) is proved **equivalent**
  to the project specification `P1.Spec.theoremDv2_ramsey` (`indep_iff_spec`), and likewise the
  `R`-forms (`indepR_iff_specR`). The key step is `witness_iff`: the independent witness notion
  (any finite vertex type, `Set`-based edges, injective functions, subgraph-embedding of
  `K^{(r)}(t,…,t)`) coincides with `P1.RamseyWitness`.
* `amir_shapira_tyomkyn_explicit_v2` and `amir_shapira_tyomkyn_quantitative_v2` are the (D-v2)
  analogues of v1's self-contained `amir_shapira_tyomkyn_quantitative` (whose statement is
  unchanged): their types use only plain Mathlib notions.
-/

open Finset

namespace P1.BridgeV2

open ASTv2Indep P1.ASTBridge

/-! ### Single notions -/

theorem induced_iff {V : Type} [Fintype V] [DecidableEq V] (r : ℕ) {f : ℕ}
    (F : Set (Finset (Fin f))) (E : Set (Finset V)) :
    InducedCopy r F E ↔ HasInducedCopy r (edgeFinset F) (edgeFinset E) := by
  constructor
  · rintro ⟨φ, hφ, h⟩
    refine ⟨⟨φ, hφ⟩, fun e he => ?_⟩
    rw [mem_edgeFinset, mem_edgeFinset, Finset.map_eq_image]
    exact h e he
  · rintro ⟨φ, h⟩
    refine ⟨φ, φ.injective, fun e he => ?_⟩
    have := h e he
    rwa [mem_edgeFinset, mem_edgeFinset, Finset.map_eq_image] at this

theorem complement_edgeFinset {V : Type} [Fintype V] [DecidableEq V] (r : ℕ)
    (E : Set (Finset V)) : edgeFinset (complement r E) = compl r (edgeFinset E) := by
  ext e
  simp [compl, complement, mem_powersetCard]

theorem blowup_iff {n : ℕ} (r t : ℕ) (E : Set (Finset (Fin n))) :
    ContainsBlowup r t E ↔ ContainsK r t (edgeFinset E) := by
  rw [containsK_iff]
  constructor
  · rintro ⟨φ, hφ, hE⟩
    refine ⟨fun i => univ.image fun j : Fin t => φ (i, j), ?_, ?_, ?_⟩
    · intro i j hij
      refine Finset.disjoint_left.2 fun x hxi hxj => ?_
      obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hxi
      obtain ⟨b, -, hb⟩ := Finset.mem_image.1 hxj
      exact hij (congrArg Prod.fst (hφ hb)).symm
    · intro i
      rw [Finset.card_image_of_injective _ (fun a b h => by simpa using hφ h), card_univ,
        Fintype.card_fin]
    · intro u hu
      have : ∀ i, ∃ j, φ (i, j) = u i := fun i => by simpa using hu i
      choose g hg using this
      have hu' : u = fun i => φ (i, g i) := funext fun i => (hg i).symm
      subst hu'
      rw [mem_edgeFinset]
      exact hE g
  · rintro ⟨U, hdisj, hcard, hu⟩
    let ψ : Fin r × Fin t → Fin n := fun p => (U p.1).orderEmbOfFin (hcard p.1) p.2
    have hmem : ∀ p, ψ p ∈ U p.1 := fun p => Finset.orderEmbOfFin_mem _ _ _
    have hinj : Function.Injective ψ := by
      rintro ⟨i, a⟩ ⟨j, b⟩ h
      by_cases hij : i = j
      · subst hij
        have : a = b := ((U i).orderEmbOfFin (hcard i)).injective h
        rw [this]
      · exact absurd (h ▸ hmem (i, a)) (Finset.disjoint_left.1 (hdisj hij) |>.mt
          (not_not.2 (hmem (j, b))) |> fun h' => by simpa using h')
    refine ⟨ψ, hinj, fun g => ?_⟩
    have := hu (fun i => ψ (i, g i)) (fun i => hmem (i, g i))
    rwa [mem_edgeFinset] at this

/-! ### Transport along a bijection of vertex types -/

section Pull

variable {V W : Type} [DecidableEq V] [DecidableEq W] (σ : V ≃ W)

/-- The r-graph on `W` corresponding to `E` on `V` under `σ`. -/
def pull (E : Set (Finset V)) : Set (Finset W) := {s | s.image σ.symm ∈ E}

omit [DecidableEq W] in
theorem pull_rgraph {r : ℕ} {E : Set (Finset V)} (hE : IsRGraph r E) : IsRGraph r (pull σ E) :=
  fun s hs => by
    have := hE _ hs
    rwa [Finset.card_image_of_injective _ σ.symm.injective] at this

omit [DecidableEq W] in
theorem pull_complement (r : ℕ) (E : Set (Finset V)) :
    complement r (pull σ E) = pull σ (complement r E) := by
  ext s
  simp only [complement, pull, Set.mem_ofPred_eq,
    Finset.card_image_of_injective _ σ.symm.injective]

theorem induced_of_pull {r f : ℕ} {F : Set (Finset (Fin f))} {E : Set (Finset V)}
    (h : InducedCopy r F (pull σ E)) : InducedCopy r F E := by
  obtain ⟨ψ, hψ, h⟩ := h
  refine ⟨σ.symm ∘ ψ, σ.symm.injective.comp hψ, fun e he => ?_⟩
  rw [h e he]
  show (e.image ψ).image σ.symm ∈ E ↔ _
  rw [Finset.image_image]

theorem blowup_of_pull {r t : ℕ} {E : Set (Finset V)} (h : ContainsBlowup r t (pull σ E)) :
    ContainsBlowup r t E := by
  obtain ⟨ψ, hψ, h⟩ := h
  refine ⟨σ.symm ∘ ψ, σ.symm.injective.comp hψ, fun g => ?_⟩
  have := h g
  change (univ.image fun i => ψ (i, g i)).image σ.symm ∈ E at this
  rw [Finset.image_image] at this
  exact this

end Pull

/-! ### Witnesses -/

/-- **The independent witness notion is `P1.RamseyWitness`.** -/
theorem witness_iff (r : ℕ) {f : ℕ} (F : Set (Finset (Fin f))) (t n : ℕ) :
    IsWitness r F t n ↔ RamseyWitness r (edgeFinset F) t n := by
  constructor
  · rintro ⟨W, _, _, hW, E, hE, h1, h2, h3⟩
    let σ : W ≃ Fin n := Fintype.equivFinOfCardEq hW
    refine ⟨edgeFinset (pull σ E), fun e he => pull_rgraph σ hE e ((mem_edgeFinset _ _).1 he),
      fun h => h1 (induced_of_pull σ ((induced_iff r F _).2 h)),
      fun h => h2 (blowup_of_pull σ ((blowup_iff r t _).2 h)), fun h => ?_⟩
    rw [← complement_edgeFinset, ← blowup_iff, pull_complement] at h
    exact h3 (blowup_of_pull σ h)
  · rintro ⟨H, hH, h1, h2, h3⟩
    refine ⟨Fin n, inferInstance, inferInstance, Fintype.card_fin n, (H : Set (Finset (Fin n))),
      fun e he => hH e he, fun h => h1 ?_, fun h => h2 ?_, fun h => h3 ?_⟩
    · have := (induced_iff r F _).1 h
      rwa [edgeFinset_coe] at this
    · have := (blowup_iff r t _).1 h
      rwa [edgeFinset_coe] at this
    · have := (blowup_iff r t _).1 h
      rwa [complement_edgeFinset, edgeFinset_coe] at this

theorem witness_set_eq (r : ℕ) {f : ℕ} (F : Set (Finset (Fin f))) (t : ℕ) :
    {n | IsWitness r F t n} = {n | RamseyWitness r (edgeFinset F) t n} := by
  ext n; exact witness_iff r F t n

theorem R_eq_ramseyR (r : ℕ) {f : ℕ} (F : Set (Finset (Fin f))) (t : ℕ) :
    ASTv2Indep.R r F t = ramseyR r (edgeFinset F) t := by
  unfold ASTv2Indep.R ramseyR; rw [witness_set_eq]

/-! ### The two statements are equivalent -/

/-- **Statement fidelity:** the independent statement is equivalent to the project's. -/
theorem indep_iff_spec : ASTv2Indep.TheoremDv2 ↔ P1.Spec.theoremDv2_ramsey := by
  constructor
  · intro h r f hr hf F hF t ht hadm n hw
    refine h r f hr hf (F : Set (Finset (Fin f))) (fun e he => hF e he) t ht hadm n ?_
    rw [witness_iff, edgeFinset_coe]
    exact hw
  · intro h r f hr hf F hF t ht hadm n hw
    exact h r f hr hf (edgeFinset F) (fun e he => hF e ((mem_edgeFinset _ _).1 he)) t ht hadm n
      ((witness_iff r F t n).1 hw)

theorem indepR_iff_specR : ASTv2Indep.TheoremDv2R ↔ P1.Spec.theoremDv2_ramseyR := by
  constructor
  · intro h r f hr hf F hF t ht hadm
    have := h r f hr hf (F : Set (Finset (Fin f))) (fun e he => hF e he) t ht hadm
    rwa [witness_set_eq, R_eq_ramseyR, edgeFinset_coe] at this
  · intro h r f hr hf F hF t ht hadm
    rw [witness_set_eq, R_eq_ramseyR]
    exact h r f hr hf (edgeFinset F) (fun e he => hF e ((mem_edgeFinset _ _).1 he)) t ht hadm

/-- The independent statement holds. -/
theorem indep_theoremDv2 : ASTv2Indep.TheoremDv2 := indep_iff_spec.2 theoremDv2_ramsey_final

theorem indep_theoremDv2R : ASTv2Indep.TheoremDv2R := indepR_iff_specR.2 theoremDv2_ramseyR_final

end P1.BridgeV2

/-! ## Self-contained top-level statements (only Mathlib notions in the types) -/

open P1 P1.ASTBridge

/-- **Theorem D, part (D-v2), written out.** For every `r ≥ 2`, every `r`-uniform `F` on `f ≥ r`
vertices, `M = C(f,r)`, every integer `t ≥ 2` with `t·log₂ t ≥ 2^{M+1}`, every `r`-uniform `H`
on `Fin n` which contains no induced `F` and such that neither `H` nor its complement contains
`K^{(r)}_{t,…,t}` satisfies `log₂ n < r·2^{r+5}·(2f)^f · t^{r−1−1/(M+1)} · (log₂ t)^{M/(M+1)}`. -/
theorem amir_shapira_tyomkyn_explicit_v2 :
    ∀ r : ℕ, 2 ≤ r →
    ∀ (f : ℕ), r ≤ f → ∀ F : Finset (Finset (Fin f)), (∀ e ∈ F, e.card = r) →
    ∀ t : ℕ, 2 ≤ t → (2 : ℝ) ^ (f.choose r + 1) ≤ (t : ℝ) * Real.logb 2 t →
    ∀ (n : ℕ) (H : Finset (Finset (Fin n))),
      (∀ e ∈ H, e.card = r) →
      (¬ ∃ φ : Fin f ↪ Fin n, ∀ e : Finset (Fin f), e.card = r → (e ∈ F ↔ e.map φ ∈ H)) →
      (¬ ∃ U : Fin r → Finset (Fin n), (Pairwise fun i j => Disjoint (U i) (U j)) ∧
          (∀ i, (U i).card = t) ∧
          ∀ u : Fin r → Fin n, (∀ i, u i ∈ U i) → Finset.univ.image u ∈ H) →
      (¬ ∃ U : Fin r → Finset (Fin n), (Pairwise fun i j => Disjoint (U i) (U j)) ∧
          (∀ i, (U i).card = t) ∧
          ∀ u : Fin r → Fin n, (∀ i, u i ∈ U i) →
            Finset.univ.image u ∈ (Finset.univ : Finset (Fin n)).powersetCard r \ H) →
      Real.logb 2 n < (r : ℝ) * 2 ^ (r + 5) * (2 * f : ℝ) ^ f *
        ((t : ℝ) ^ ((r : ℝ) - 1 - 1 / ((f.choose r : ℝ) + 1)) *
          Real.logb 2 t ^ ((f.choose r : ℝ) / ((f.choose r : ℝ) + 1))) := by
  intro r hr f hf F hF t ht hadm n H hH hind hK hKc
  refine theoremDv2_ramsey_final r f hr hf F hF t ht hadm n ⟨H, hH, hind, ?_, ?_⟩
  · rwa [containsK_iff]
  · rwa [containsK_iff]

/-- **Corollary D′, self-contained quantitative form:** every power saving `c < 1/(C(f,r)+1)` works, for all
`t ≥ t₀`, with `log₂ n < t^{r−1−c}` (v1's `amir_shapira_tyomkyn_quantitative`, unchanged, has the
single saving `c = (r−1)/(4M(r−1)+1)` and the bound `(t+1)^{r−1−c}`). The threshold is explicit:
`t₀ = max(⌈2^{x₀(F,c)}⌉, 2^{M+1})` with `x₀` as in `P1.thrXv2` (see `theoremDv2_power_nat_final`). -/
theorem amir_shapira_tyomkyn_quantitative_v2 :
    ∀ r : ℕ, 2 ≤ r →
    ∀ (f : ℕ), r ≤ f → ∀ F : Finset (Finset (Fin f)), (∀ e ∈ F, e.card = r) →
    ∀ c : ℝ, c < 1 / ((f.choose r : ℝ) + 1) →
    ∃ t₀ : ℕ, ∀ t : ℕ, t₀ ≤ t →
    ∀ (n : ℕ) (H : Finset (Finset (Fin n))),
      (∀ e ∈ H, e.card = r) →
      (¬ ∃ φ : Fin f ↪ Fin n, ∀ e : Finset (Fin f), e.card = r → (e ∈ F ↔ e.map φ ∈ H)) →
      (¬ ∃ U : Fin r → Finset (Fin n), (Pairwise fun i j => Disjoint (U i) (U j)) ∧
          (∀ i, (U i).card = t) ∧
          ∀ u : Fin r → Fin n, (∀ i, u i ∈ U i) → Finset.univ.image u ∈ H) →
      (¬ ∃ U : Fin r → Finset (Fin n), (Pairwise fun i j => Disjoint (U i) (U j)) ∧
          (∀ i, (U i).card = t) ∧
          ∀ u : Fin r → Fin n, (∀ i, u i ∈ U i) →
            Finset.univ.image u ∈ (Finset.univ : Finset (Fin n)).powersetCard r \ H) →
      Real.logb 2 n < (t : ℝ) ^ ((r : ℝ) - 1 - c) := by
  intro r hr f hf F hF c hc
  refine ⟨_, fun t ht n H hH hind hK hKc =>
    theoremDv2_power_nat_final r f hr hf F hF c hc t ht n ⟨H, hH, hind, ?_, ?_⟩⟩
  · rwa [containsK_iff]
  · rwa [containsK_iff]

/-- Corollary D′ covers the saving of part (D-v1): `(r−1)/(4M(r−1)+1) < 1/(M+1)` for `r ≥ 2`, `M ≥ 1`. -/
theorem saveC_lt_v2_range (r M : ℕ) (hr : 2 ≤ r) (hM : 1 ≤ M) :
    saveC r M < 1 / ((M : ℝ) + 1) := by
  unfold saveC
  have h1 : (1 : ℝ) ≤ (r : ℝ) - 1 := by
    have : (2 : ℝ) ≤ r := by exact_mod_cast hr
    linarith
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  rw [div_lt_div_iff₀ (by nlinarith) (by linarith)]
  nlinarith

#print axioms P1.BridgeV2.indep_iff_spec
#print axioms P1.BridgeV2.indepR_iff_specR
#print axioms P1.BridgeV2.indep_theoremDv2
#print axioms P1.BridgeV2.indep_theoremDv2R
#print axioms P1.BridgeV2.witness_iff
#print axioms amir_shapira_tyomkyn_explicit_v2
#print axioms amir_shapira_tyomkyn_quantitative_v2
#print axioms saveC_lt_v2_range
