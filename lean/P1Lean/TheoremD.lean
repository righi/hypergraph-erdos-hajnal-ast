import P1Lean.Defs

/-!
# Theorem D and Theorem C from Corollary 2 and Lemma 6.1 (proof-v3.md §6.2)

Corollary 2 and Lemma 6.1 are taken as explicit hypotheses (`Cor2Stmt`, `Lemma61Stmt`, verbatim
copies of the specifications `P1.Spec.corollary2` and `P1.Spec.lemma61` from `Statements.lean`,
monomorphised to `Type`; `Final.lean` checks `Cor2Stmt = Spec.corollary2.{0}` and
`Lemma61Stmt = Spec.lemma61.{0}` by `rfl`).
-/

namespace P1

open Finset Filter Asymptotics

/-- Verbatim copy of the specification `P1.Spec.corollary2` (universe `Type`). -/
def Cor2Stmt : Prop :=
  ∀ {α : Type} [DecidableEq α] (k N t : ℕ) (_hk : 2 ≤ k)
    (V : Fin k → Finset α) (_hV : PairwiseDisjointClasses V) (_hN : ∀ i, (V i).card = N)
    (P : Finset (Finset α)) (_hP : IsPartiteGraph k V P)
    (G : Finset (Fin k → α)) (_hGS : G ⊆ simplices V P)
    (σ η : ℝ) (_hσ0 : 0 < σ) (_hσ : σ ≤ sigmaDens V P N)
    (_hη : etaDefect V P G ≤ η) (_hη2 : η ≤ 1 / 2)
    (_hNk : k ^ 2 ≤ N) (_ht2 : 2 ≤ t) (_htN : (t : ℝ) ≤ Real.sqrt N / Real.exp 1)
    (_hyp : (k : ℝ) * (2 * t : ℝ) ^ (k - 1) / σ + (2 * t : ℝ) ^ k * hb η
            ≤ (1 / 8) * t * Real.logb 2 N),
    PartiteContainsK V G t

/-- Verbatim copy of the specification `P1.Spec.lemma61` (universe `Type`). -/
def Lemma61Stmt : Prop :=
  ∀ (k f : ℕ) (_hk : 2 ≤ k) (_hf : 1 ≤ f) (F : Finset (Finset (Fin f)))
    (_hF : IsUniform k F) (ρ : ℝ) (_hρ0 : 0 < ρ) (_hρ : ρ ≤ 1 / 2)
    {α : Type} [DecidableEq α] [Fintype α] (H : Finset (Finset α)) (_hH : IsUniform k H)
    (_hn : 2 * f ≤ Fintype.card α)
    (_hdH : IsDense k (ρ ^ (f.choose k) * ((2 * f : ℝ) ^ f)⁻¹ / 4) ρ H)
    (_hdHc : IsDense k (ρ ^ (f.choose k) * ((2 * f : ℝ) ^ f)⁻¹ / 4) ρ (compl k H)),
    HasInducedCopy k F H

/-! ### (1.1) -/

/-- Inequality (1.1): `h(η) ≤ η log(e/η)` for `0 < η ≤ 1`. -/
theorem hb_le' (η : ℝ) (h0 : 0 < η) (h1 : η ≤ 1) :
    hb η ≤ η * Real.logb 2 (Real.exp 1 / η) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  unfold hb Real.logb
  rw [mul_div_assoc', div_le_div_iff_of_pos_right hl2]
  unfold Real.binEntropy
  rw [Real.log_div (Real.exp_pos 1).ne' h0.ne', Real.log_exp, Real.log_inv]
  have key : (1 - η) * Real.log (1 - η)⁻¹ ≤ η := by
    rcases eq_or_lt_of_le h1 with h | h
    · subst h; simp
    · have hpos : 0 < 1 - η := by linarith
      rw [Real.log_inv]
      have := Real.one_sub_inv_le_log_of_pos hpos
      have e : (1 - η) * (1 - (1 - η)⁻¹) = -η := by field_simp; ring
      nlinarith
  nlinarith

/-! ### Combinatorial lemmas -/

section Comb

variable {α : Type} [DecidableEq α]

/-- `ContainsK` is monotone in `t`. -/
theorem containsK_mono [Fintype α] {r t t' : ℕ} (htt : t ≤ t') {H : Finset (Finset α)}
    (h : ContainsK r t' H) : ContainsK r t H := by
  obtain ⟨U, hUd, hUc, hU⟩ := h
  choose W hW hWc using fun i => Finset.exists_subset_card_eq (s := U i) (n := t)
    (by rw [hUc i]; exact htt)
  refine ⟨W, fun i j hij => (hUd hij).mono (hW i) (hW j), hWc, fun u hu => hU u ?_⟩
  exact Fintype.piFinset_subset W U hW hu

omit [DecidableEq α] in
/-- A simplex of disjoint classes is injective. -/
theorem simplex_injective {k : ℕ} {V : Fin k → Finset α} (hV : PairwiseDisjointClasses V)
    {v : Fin k → α} (hv : ∀ i, v i ∈ V i) : Function.Injective v := by
  intro i j hij
  by_contra hne
  exact Finset.disjoint_left.mp (hV hne) (hv i) (hij ▸ hv j)

theorem mem_simplices_iff {k : ℕ} {V : Fin k → Finset α} {P : Finset (Finset α)}
    {v : Fin k → α} : v ∈ simplices V P ↔
      (∀ i, v i ∈ V i) ∧ ∀ i : Fin k, (univ.erase i).image v ∈ P := by
  unfold simplices
  rw [Finset.mem_filter, Fintype.mem_piFinset]

theorem image_comp_inl {β γ ι : Type} [DecidableEq β] [DecidableEq γ] (s : Finset ι)
    (v : ι → β) :
    s.image (fun i => (Sum.inl (v i) : β ⊕ γ)) = (s.image v).map Function.Embedding.inl := by
  rw [Finset.map_eq_image, Finset.image_image]; rfl

end Comb

/-! ### Padding -/

section Pad

variable {α : Type} [DecidableEq α] {r n : ℕ}

/-- Lift a tuple into the padded type. -/
def liftE (r : ℕ) (γ : Type) : (Fin r → α) ↪ (Fin r → α ⊕ γ) :=
  ⟨fun v i => Sum.inl (v i), fun _ _ h => funext fun i => Sum.inl_injective (congrFun h i)⟩

/-- Simplices in the padded setting: when the classes `V'` restrict to `V` on `inl` and every
member of `P'` is the image of a member of `P`, the simplices are exactly the lifts. -/
theorem simplices_pad {γ : Type} [DecidableEq γ] (hr : 2 ≤ r) (V : Fin r → Finset α)
    (P : Finset (Finset α)) (V' : Fin r → Finset (α ⊕ γ))
    (hV' : ∀ i x, Sum.inl x ∈ V' i ↔ x ∈ V i) :
    simplices V' (P.image fun s => s.map Function.Embedding.inl) =
      (simplices V P).map (liftE r γ) := by
  have : Nontrivial (Fin r) := Fin.nontrivial_iff_two_le.mpr hr
  ext w
  simp only [Finset.mem_map, mem_simplices_iff, Finset.mem_image]
  constructor
  · rintro ⟨hw, hf⟩
    have hl : ∀ i, ∃ y, w i = Sum.inl y := by
      intro i
      obtain ⟨j, hj⟩ := exists_ne i
      obtain ⟨s, -, hs⟩ := hf j
      have : w i ∈ s.map Function.Embedding.inl := by
        rw [hs]; exact Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hj.symm, mem_univ _⟩)
      obtain ⟨y, -, hy⟩ := Finset.mem_map.mp this
      exact ⟨y, hy.symm⟩
    choose y hy using hl
    have hwy : w = liftE r γ y := funext hy
    subst hwy
    refine ⟨y, ⟨fun i => (hV' i (y i)).mp (hw i), fun j => ?_⟩, rfl⟩
    obtain ⟨s, hsP, hs⟩ := hf j
    have : (liftE r γ y : Fin r → α ⊕ γ) = fun i => Sum.inl (y i) := rfl
    rw [this, image_comp_inl] at hs
    rwa [← Finset.map_injective _ hs]
  · rintro ⟨v, ⟨hv, hf⟩, rfl⟩
    refine ⟨fun i => (hV' i (v i)).mpr (hv i), fun j => ⟨_, hf j, ?_⟩⟩
    exact (image_comp_inl _ v).symm

/-- **Corollary 2 with padding**: the classes need only have size `≤ n` (padding to exactly `n`
with fresh vertices in `α ⊕ (Fin r × Fin n)`). -/
theorem pad_cor2 (h2 : Cor2Stmt) (r n t : ℕ) (hr : 2 ≤ r) (V : Fin r → Finset α)
    (hV : PairwiseDisjointClasses V) (hVn : ∀ i, (V i).card ≤ n)
    (P : Finset (Finset α)) (hP : IsPartiteGraph r V P)
    (G : Finset (Fin r → α)) (hGS : G ⊆ simplices V P)
    (σ η : ℝ) (hσ0 : 0 < σ) (hσ : σ ≤ sigmaDens V P n)
    (hη : etaDefect V P G ≤ η) (hη2 : η ≤ 1 / 2)
    (hNk : r ^ 2 ≤ n) (ht2 : 2 ≤ t) (htN : (t : ℝ) ≤ Real.sqrt n / Real.exp 1)
    (hyp : (r : ℝ) * (2 * t : ℝ) ^ (r - 1) / σ + (2 * t : ℝ) ^ r * hb η
            ≤ (1 / 8) * t * Real.logb 2 n) :
    PartiteContainsK V G t := by
  choose W _ hWc using fun i => Finset.exists_subset_card_eq
    (s := (univ : Finset (Fin n))) (n := n - (V i).card) (by simp)
  let γ := Fin r × Fin n
  let V' : Fin r → Finset (α ⊕ γ) := fun i => (V i).map Function.Embedding.inl ∪
    (W i).map ⟨fun j => Sum.inr (i, j), fun a b h => congrArg Prod.snd (Sum.inr_injective h)⟩
  have hV'l : ∀ i x, Sum.inl x ∈ V' i ↔ x ∈ V i := by intro i x; simp [V']
  have hV'c : ∀ i, (V' i).card = n := by
    intro i
    rw [card_union_of_disjoint, card_map, card_map, hWc]
    · have := hVn i; omega
    · rw [disjoint_left]; intro x hx hx'; simp at hx hx'
      obtain ⟨y, -, rfl⟩ := hx; obtain ⟨_, -, h⟩ := hx'; exact Sum.inr_ne_inl h
  have hV'd : PairwiseDisjointClasses V' := by
    intro i j hij
    rw [disjoint_left]
    intro x hxi hxj
    rcases x with y | ⟨k, a⟩
    · exact disjoint_left.mp (hV hij) ((hV'l i y).mp hxi) ((hV'l j y).mp hxj)
    · simp only [V', mem_union, Finset.mem_map] at hxi hxj
      obtain ⟨_, -, h1⟩ | ⟨b, -, h1⟩ := hxi
      · exact Sum.inl_ne_inr h1
      obtain ⟨_, -, h2⟩ | ⟨c, -, h2⟩ := hxj
      · exact Sum.inl_ne_inr h2
      have e1 : i = k := congrArg Prod.fst (Sum.inr_injective h1)
      have e2 : j = k := congrArg Prod.fst (Sum.inr_injective h2)
      exact hij (e1.trans e2.symm)
  let P' : Finset (Finset (α ⊕ γ)) := P.image fun s => s.map Function.Embedding.inl
  have hP' : IsPartiteGraph r V' P' := by
    intro s' hs'
    obtain ⟨s, hs, rfl⟩ := mem_image.mp hs'
    obtain ⟨hc, hx, hle⟩ := hP s hs
    refine ⟨by rw [card_map, hc], ?_, ?_⟩
    · intro x hx'
      obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx'
      obtain ⟨i, hi⟩ := hx y hy
      exact ⟨i, (hV'l i y).mpr hi⟩
    · intro i
      have hsub : s.map Function.Embedding.inl ∩ V' i ⊆ (s ∩ V i).map Function.Embedding.inl := by
        intro x hx'
        rw [mem_inter] at hx'
        obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx'.1
        exact mem_map_of_mem _ (mem_inter.mpr ⟨hy, (hV'l i y).mp hx'.2⟩)
      exact (card_le_card hsub).trans (by rw [card_map]; exact hle i)
  have hS := simplices_pad hr V P V' hV'l
  let G' := G.map (liftE r γ)
  have hG'S : G' ⊆ simplices V' P' := hS ▸ map_subset_map.mpr hGS
  have hsig : sigmaDens V' P' n = sigmaDens V P n := by unfold sigmaDens; rw [hS, card_map]
  have heta : etaDefect V' P' G' = etaDefect V P G := by
    unfold etaDefect; rw [hS, card_map, card_map]
  obtain ⟨U', hU', hUG⟩ := h2 r n t hr V' hV'd hV'c P' hP' G' hG'S σ η hσ0 (hsig ▸ hσ)
    (heta ▸ hη) hη2 hNk ht2 htN hyp
  have hne : ∀ i, (U' i).Nonempty := fun i => card_pos.mp (by rw [(hU' i).2]; omega)
  choose u0 hu0 using hne
  have hl : ∀ i, ∀ x ∈ U' i, ∃ y, x = Sum.inl y := by
    intro i x hx
    have hmem : Function.update u0 i x ∈ G' := hUG (Fintype.mem_piFinset.mpr fun j => by
      rcases eq_or_ne j i with rfl | hj
      · simpa using hx
      · simpa [hj] using hu0 j)
    obtain ⟨v, -, hv⟩ := Finset.mem_map.mp hmem
    refine ⟨v i, ?_⟩
    have := congrFun hv i
    simp only [Function.update_self] at this
    exact this.symm
  refine ⟨fun i => (U' i).preimage Sum.inl Sum.inl_injective.injOn, fun i => ⟨?_, ?_⟩, ?_⟩
  · intro y hy; rw [mem_preimage] at hy; exact (hV'l i y).mp ((hU' i).1 hy)
  · classical
    rw [card_preimage, filter_true_of_mem, (hU' i).2]
    intro x hx; obtain ⟨y, rfl⟩ := hl i x hx; exact ⟨y, rfl⟩
  · intro u hu
    have : liftE r γ u ∈ G' := hUG (Fintype.mem_piFinset.mpr fun i => by
      have := Fintype.mem_piFinset.mp hu i; rwa [mem_preimage] at this)
    obtain ⟨v, hv, hvu⟩ := Finset.mem_map.mp this
    rwa [← (liftE r γ).injective hvu]

end Pad

/-! ### The combinatorial core of Theorem D -/

/-- If `A` is not r-(σ,η)-dense and `B` contains every r-set outside `A`, then (under the
hypotheses of Corollary 2 with `N = |V(H)|`) `B ⊇ K^{(r)}(t,…,t)`. -/
theorem containsK_of_not_dense (h2 : Cor2Stmt) {α : Type} [DecidableEq α] [Fintype α]
    (r t : ℕ) (hr : 2 ≤ r) (A B : Finset (Finset α))
    (hAB : ∀ s : Finset α, s.card = r → s ∉ A → s ∈ B)
    (σ η : ℝ) (hσ0 : 0 < σ) (hη2 : η ≤ 1 / 2)
    (hNk : r ^ 2 ≤ Fintype.card α) (ht2 : 2 ≤ t)
    (htN : (t : ℝ) ≤ Real.sqrt (Fintype.card α) / Real.exp 1)
    (hyp : (r : ℝ) * (2 * t : ℝ) ^ (r - 1) / σ + (2 * t : ℝ) ^ r * hb η
            ≤ (1 / 8) * t * Real.logb 2 (Fintype.card α))
    (hnd : ¬ IsDense r σ η A) : ContainsK r t B := by
  unfold IsDense at hnd
  push Not at hnd
  obtain ⟨V, hV, P, hP, hσS, hlt⟩ := hnd
  set S := simplices V P with hSdef
  set n := Fintype.card α with hndef
  have hn : (0 : ℝ) < n := by
    have : 0 < n := by nlinarith
    exact_mod_cast this
  have hSpos : (0 : ℝ) < S.card := lt_of_lt_of_le (by positivity) hσS
  let G := S.filter fun v => univ.image v ∈ B
  have hcard : (S.card : ℝ) - (S.filter fun v => univ.image v ∈ A).card ≤ G.card := by
    have h1 := card_filter_add_card_filter_not (s := S) (fun v => univ.image v ∈ A)
    have h2 : (S.filter fun v => ¬ univ.image v ∈ A) ⊆ G := by
      intro v hv
      rw [mem_filter] at hv ⊢
      refine ⟨hv.1, hAB _ ?_ hv.2⟩
      rw [card_image_of_injective _ (simplex_injective hV (mem_simplices_iff.mp hv.1).1),
        card_univ, Fintype.card_fin]
    have h3 := card_le_card h2
    have h4 : (S.card : ℝ) = ((S.filter fun v => univ.image v ∈ A).card : ℝ) +
        ((S.filter fun v => ¬ univ.image v ∈ A).card : ℝ) := by exact_mod_cast h1.symm
    have h5 : ((S.filter fun v => ¬ univ.image v ∈ A).card : ℝ) ≤ G.card := by exact_mod_cast h3
    linarith
  have hGS : G ⊆ S := filter_subset _ _
  have hsig : σ ≤ sigmaDens V P n := by
    unfold sigmaDens; rw [le_div_iff₀ (by positivity)]; exact hσS
  have heta : etaDefect V P G ≤ η := by
    unfold etaDefect; rw [sub_le_comm, le_div_iff₀ hSpos]; linarith
  obtain ⟨U, hU, hUG⟩ := pad_cor2 h2 r n t hr V hV (fun i => card_le_univ _) P hP G hGS σ η
    hσ0 hsig heta hη2 hNk ht2 htN hyp
  refine ⟨U, fun i j hij => (hV hij).mono (hU i).1 (hU j).1, fun i => (hU i).2, fun u hu => ?_⟩
  exact (mem_filter.mp (hUG hu)).2

/-- The `σ = ε(F,η)` of Lemma 6.1. -/
noncomputable def sigF (r f : ℕ) (η : ℝ) : ℝ := η ^ (f.choose r) * ((2 * f : ℝ) ^ f)⁻¹ / 4

theorem sigF_pos (r f : ℕ) (hf : 1 ≤ f) (η : ℝ) (hη : 0 < η) : 0 < sigF r f η := by
  unfold sigF
  have h1 : (1 : ℝ) ≤ f := by exact_mod_cast hf
  have : (0 : ℝ) < 2 * f := by linarith
  positivity

/-- **Core of Theorem D** (combinatorial part): with explicit parameters satisfying the
conditions (i) and (3.3) of §6.2, an induced-F-free `H` has `H` or `H̄` containing `K(t,…,t)`. -/
theorem core (h2 : Cor2Stmt) (h6 : Lemma61Stmt) (r f : ℕ) (hr : 2 ≤ r) (hf : r ≤ f)
    (F : Finset (Finset (Fin f))) (hF : IsUniform r F) (n : ℕ) (H : Finset (Finset (Fin n)))
    (hH : IsUniform r H) (hHF : ¬ HasInducedCopy r F H) (η : ℝ) (t : ℕ) (hη0 : 0 < η)
    (hη : η ≤ 1 / 2) (hn : 2 * f ≤ n) (hnr : r ^ 2 ≤ n) (ht2 : 2 ≤ t)
    (htn : (t : ℝ) ≤ Real.sqrt n / Real.exp 1)
    (hyp : (r : ℝ) * (2 * t : ℝ) ^ (r - 1) / sigF r f η + (2 * t : ℝ) ^ r * hb η
            ≤ (1 / 8) * t * Real.logb 2 n) :
    ContainsK r t H ∨ ContainsK r t (compl r H) := by
  have hσ0 := sigF_pos r f (by omega) η hη0
  have hcard : Fintype.card (Fin n) = n := Fintype.card_fin n
  by_contra hcon
  push Not at hcon
  apply hHF
  refine h6 r f hr (by omega) F hF η hη0 hη H hH (by rw [hcard]; exact hn) ?_ ?_
  · by_contra hd
    exact hcon.2 (containsK_of_not_dense h2 r t hr H (compl r H)
      (fun s hs hsA => by simp [compl, mem_powersetCard, hs, hsA]) (sigF r f η) η hσ0
      hη (by rwa [hcard]) ht2 (by rwa [hcard]) (by rwa [hcard]) hd)
  · by_contra hd
    exact hcon.1 (containsK_of_not_dense h2 r t hr (compl r H) H
      (fun s hs hsA => by simpa [compl, mem_sdiff, mem_powersetCard, hs] using hsA) (sigF r f η)
      η hσ0 hη (by rwa [hcard]) ht2 (by rwa [hcard]) (by rwa [hcard]) hd)

/-! ### Exponents -/

/-- `b = 1/(r−1) + 1/(4M(r−1)²)` (a copy of `P1.expB` from `Statements.lean`). -/
noncomputable def expB' (r M : ℕ) : ℝ := 1 / ((r : ℝ) - 1) + 1 / (4 * M * ((r : ℝ) - 1) ^ 2)

/-- `c = (r−1)/(4M(r−1)+1)` (a copy of `P1.saveC` from `Statements.lean`). -/
noncomputable def saveC' (r M : ℕ) : ℝ := ((r : ℝ) - 1) / (4 * M * ((r : ℝ) - 1) + 1)

/-- `a = 1/(2M(r−1))`. -/
noncomputable def expA (r M : ℕ) : ℝ := 1 / (2 * M * ((r : ℝ) - 1))

section Exps

variable {r M : ℕ} (hr : 2 ≤ r) (hM : 1 ≤ M)
include hr hM

theorem expA_pos : 0 < expA r M := by
  have h1 : (1 : ℝ) ≤ r - 1 := by have : (2 : ℝ) ≤ r := by exact_mod_cast hr
                                  linarith
  have h2 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  unfold expA; positivity

theorem expB_pos : 0 < expB' r M := by
  have h1 : (1 : ℝ) ≤ r - 1 := by have : (2 : ℝ) ≤ r := by exact_mod_cast hr
                                  linarith
  have h2 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  unfold expB'; positivity

theorem saveC_pos : 0 < saveC' r M := by
  have h1 : (1 : ℝ) ≤ r - 1 := by have : (2 : ℝ) ≤ r := by exact_mod_cast hr
                                  linarith
  have h2 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  unfold saveC'; positivity

/-- `b(r−1) − a = 1 − a/2`. -/
theorem exp_D1 : expB' r M * ((r : ℝ) - 1) - expA r M = 1 - expA r M / 2 := by
  have h1 : (1 : ℝ) ≤ r - 1 := by have : (2 : ℝ) ≤ r := by exact_mod_cast hr
                                  linarith
  have h2 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  unfold expB' expA
  have : (r : ℝ) - 1 ≠ 0 := by linarith
  have : (M : ℝ) ≠ 0 := by linarith
  field_simp
  ring

/-- `b(r−2) + aM < 1`. -/
theorem exp_D2 : expB' r M * ((r : ℝ) - 2) + expA r M * M < 1 := by
  have h1 : (1 : ℝ) ≤ r - 1 := by have : (2 : ℝ) ≤ r := by exact_mod_cast hr
                                  linarith
  have h2 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  set R : ℝ := r - 1 with hR
  have hr2 : (r : ℝ) - 2 = R - 1 := by rw [hR]; ring
  rw [hr2]
  unfold expB' expA
  rw [← hR]
  have hR0 : 0 < R := by linarith
  have hM0 : (0 : ℝ) < M := by linarith
  have key : 1 - ((1 / R + 1 / (4 * M * R ^ 2)) * (R - 1) + 1 / (2 * M * R) * M)
      = (2 * M * R - (R - 1)) / (4 * M * R ^ 2) := by
    field_simp; ring
  have : 0 < (2 * M * R - (R - 1)) / (4 * M * R ^ 2) := by
    apply div_pos _ (by positivity); nlinarith
  linarith

/-- `1/b = r − 1 − c`. -/
theorem inv_expB : 1 / expB' r M = (r : ℝ) - 1 - saveC' r M := by
  have h1 : (1 : ℝ) ≤ r - 1 := by have : (2 : ℝ) ≤ r := by exact_mod_cast hr
                                  linarith
  have h2 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  set R : ℝ := r - 1 with hR
  unfold expB' saveC'
  rw [← hR]
  have hR0 : 0 < R := by linarith
  have hM0 : (0 : ℝ) < M := by linarith
  have : 4 * M * R + 1 ≠ 0 := by positivity
  field_simp
  ring

end Exps

/-! ### Asymptotic lemmas (in the real variable `L = log₂ n`) -/

/-- `C log L + D ≤ L^p` eventually, for `p > 0`. -/
theorem ev_log_le_rpow {p : ℝ} (hp : 0 < p) (C D : ℝ) :
    ∀ᶠ L : ℝ in atTop, C * Real.log L + D ≤ L ^ p := by
  have h1 := (isLittleO_log_rpow_atTop hp).bound (c := 1 / (2 * (|C| + 1))) (by positivity)
  have h2 := (tendsto_rpow_atTop hp).eventually_ge_atTop (2 * |D|)
  filter_upwards [h1, h2, eventually_gt_atTop 0] with L h1 h2 h3
  have hLp : 0 < L ^ p := Real.rpow_pos_of_pos h3 p
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hLp] at h1
  have hC : C * Real.log L ≤ |C| * |Real.log L| := by
    rw [← abs_mul]; exact le_abs_self _
  have hC2 : |C| * |Real.log L| ≤ |C| * (1 / (2 * (|C| + 1)) * L ^ p) :=
    mul_le_mul_of_nonneg_left h1 (abs_nonneg C)
  have hC3 : |C| * (1 / (2 * (|C| + 1)) * L ^ p) ≤ L ^ p / 2 := by
    rw [show |C| * (1 / (2 * (|C| + 1)) * L ^ p) = (|C| / (|C| + 1)) * (L ^ p / 2) by
      field_simp]
    have : |C| / (|C| + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    nlinarith
  have hD : D ≤ |D| := le_abs_self D
  linarith

/-- `e · L^b ≤ 2^{L/2}` eventually. -/
theorem ev_exp_le (b : ℝ) : ∀ᶠ L : ℝ in atTop, Real.exp 1 * L ^ b ≤ (2 : ℝ) ^ (L / 2) := by
  have h1 := (isLittleO_rpow_exp_pos_mul_atTop b (b := Real.log 2 / 2)
    (by have := Real.log_pos one_lt_two; positivity)).bound (c := (Real.exp 1)⁻¹) (by positivity)
  filter_upwards [h1, eventually_gt_atTop 0] with L h1 h3
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos h3 b),
    abs_of_pos (Real.exp_pos _)] at h1
  rw [Real.rpow_def_of_pos two_pos]
  have : Real.exp 1 * L ^ b ≤ Real.exp 1 * ((Real.exp 1)⁻¹ * Real.exp (Real.log 2 / 2 * L)) :=
    mul_le_mul_of_nonneg_left h1 (Real.exp_pos 1).le
  rw [← mul_assoc, mul_inv_cancel₀ (Real.exp_pos 1).ne', one_mul] at this
  convert this using 2; ring

/-- `C · L^e ≤ L` eventually, for `e < 1`. -/
theorem ev_const_rpow_le {e : ℝ} (he : e < 1) (C : ℝ) :
    ∀ᶠ L : ℝ in atTop, C * L ^ e ≤ L := by
  have h2 := (tendsto_rpow_atTop (sub_pos.mpr he)).eventually_ge_atTop C
  filter_upwards [h2, eventually_gt_atTop 0] with L h2 h3
  have : L ^ (1 - e) * L ^ e = L := by
    rw [← Real.rpow_add h3, sub_add_cancel, Real.rpow_one]
  calc C * L ^ e ≤ L ^ (1 - e) * L ^ e :=
        mul_le_mul_of_nonneg_right h2 (Real.rpow_pos_of_pos h3 e).le
    _ = L := this

/-- `(x+1)^p ≤ δ x^q` eventually, for `0 < p < q`, `δ > 0`. -/
theorem ev_rpow_le {p q δ : ℝ} (hp : 0 < p) (hpq : p < q) (hδ : 0 < δ) :
    ∀ᶠ x : ℝ in atTop, (x + 1) ^ p ≤ δ * x ^ q := by
  have h2 := (tendsto_rpow_atTop (sub_pos.mpr hpq)).eventually_ge_atTop ((2 : ℝ) ^ p / δ)
  filter_upwards [h2, eventually_ge_atTop 1] with x h2 h3
  have hx : 0 < x := by linarith
  calc (x + 1) ^ p ≤ (2 * x) ^ p := Real.rpow_le_rpow (by linarith) (by linarith) hp.le
    _ = 2 ^ p * x ^ p := Real.mul_rpow (by norm_num) hx.le
    _ ≤ (δ * x ^ (q - p)) * x ^ p := by
        apply mul_le_mul_of_nonneg_right _ (Real.rpow_pos_of_pos hx p).le
        rwa [div_le_iff₀ hδ, mul_comm] at h2
    _ = δ * x ^ q := by rw [mul_assoc, ← Real.rpow_add hx, sub_add_cancel]

/-! ### The conditions (i), (D1), (D2) -/

/-- All the `L`-conditions of §6.2 hold for large `L`. -/
theorem ev_conds (r f : ℕ) (hr : 2 ≤ r) (hf : r ≤ f) :
    ∀ᶠ L : ℝ in atTop, 1 < L ∧ L ^ (-expA r (f.choose r)) ≤ 1 / 2 ∧
      2 ≤ L ^ expB' r (f.choose r) ∧
      Real.exp 1 * L ^ expB' r (f.choose r) ≤ (2 : ℝ) ^ (L / 2) ∧
      (2 : ℝ) ^ (r + 4) * (Real.logb 2 (Real.exp 1) + expA r (f.choose r) * Real.logb 2 L)
        ≤ L ^ (expA r (f.choose r) / 2) ∧
      (r : ℝ) * 2 ^ (r + 5) * (2 * f : ℝ) ^ f *
        L ^ (expB' r (f.choose r) * ((r : ℝ) - 2) + expA r (f.choose r) * (f.choose r)) ≤ L := by
  have hM : 1 ≤ f.choose r := Nat.choose_pos hf
  have ha := expA_pos hr hM
  have hb := expB_pos hr hM
  have q2 : ∀ᶠ L : ℝ in atTop, L ^ (-expA r (f.choose r)) ≤ 1 / 2 :=
    (tendsto_rpow_neg_atTop ha).eventually (eventually_le_nhds (by norm_num))
  have q5 := ev_log_le_rpow (half_pos ha) (2 ^ (r + 4) * expA r (f.choose r) / Real.log 2)
    (2 ^ (r + 4) * Real.logb 2 (Real.exp 1))
  filter_upwards [eventually_gt_atTop 1, q2, (tendsto_rpow_atTop hb).eventually_ge_atTop 2,
    ev_exp_le _, q5, ev_const_rpow_le (exp_D2 hr hM) _] with L h1 h2 h3 h4 h5 h6
  refine ⟨h1, h2, h3, h4, ?_, h6⟩
  refine le_of_eq_of_le ?_ h5
  unfold Real.logb; ring

/-- Inequality (3.3) of Corollary 2 from (D1), (D2) and `t ≤ L^b`. -/
theorem hyp_of (r f : ℕ) (hr : 2 ≤ r) (hf : r ≤ f) (L T : ℝ) (hL : 1 < L) (hT0 : 0 ≤ T)
    (hTL : T ≤ L ^ expB' r (f.choose r)) (hη : L ^ (-expA r (f.choose r)) ≤ 1)
    (h5 : (2 : ℝ) ^ (r + 4) * (Real.logb 2 (Real.exp 1) + expA r (f.choose r) * Real.logb 2 L)
        ≤ L ^ (expA r (f.choose r) / 2))
    (h6 : (r : ℝ) * 2 ^ (r + 5) * (2 * f : ℝ) ^ f *
        L ^ (expB' r (f.choose r) * ((r : ℝ) - 2) + expA r (f.choose r) * (f.choose r)) ≤ L) :
    (r : ℝ) * (2 * T) ^ (r - 1) / sigF r f (L ^ (-expA r (f.choose r)))
      + (2 * T) ^ r * hb (L ^ (-expA r (f.choose r))) ≤ 1 / 8 * T * L := by
  have hM : 1 ≤ f.choose r := Nat.choose_pos hf
  have hD1 := exp_D1 hr hM
  have hL0 : 0 < L := by linarith
  have hf1 : (0 : ℝ) < 2 * f := by
    have : (2 : ℝ) ≤ f := by exact_mod_cast (hr.trans hf)
    linarith
  set M := f.choose r with hMdef
  set a := expA r M with hadef
  set b := expB' r M with hbdef
  set η := L ^ (-a) with hηdef
  have hη0 : 0 < η := Real.rpow_pos_of_pos hL0 _
  have hTpow : ∀ k : ℕ, T ^ k ≤ L ^ (b * k) := fun k => by
    rw [Real.rpow_mul hL0.le, Real.rpow_natCast]; exact pow_le_pow_left₀ hT0 hTL k
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 2 := ⟨r - 2, by omega⟩
  have e1 : m + 2 - 1 = m + 1 := by omega
  rw [e1]
  -- the simplex term
  have hsig : 1 / sigF (m + 2) f η = 4 * (2 * f : ℝ) ^ f * L ^ (a * M) := by
    unfold sigF
    rw [← hMdef, hηdef, ← Real.rpow_natCast, ← Real.rpow_mul hL0.le, neg_mul,
      Real.rpow_neg hL0.le]
    have : (0 : ℝ) < L ^ (a * M) := Real.rpow_pos_of_pos hL0 _
    field_simp
  have c1 : ((m + 2 : ℕ) : ℝ) * 2 ^ (m + 1) * T ^ m * (1 / sigF (m + 2) f η) ≤ L / 16 := by
    rw [hsig]
    have hm : (((m + 2 : ℕ) : ℝ) - 2) = m := by push_cast; ring
    rw [hm, Real.rpow_add hL0] at h6
    calc _ ≤ ((m + 2 : ℕ) : ℝ) * 2 ^ (m + 1) * L ^ (b * m) *
          (4 * (2 * f : ℝ) ^ f * L ^ (a * M)) := by gcongr; exact hTpow m
      _ = (((m + 2 : ℕ) : ℝ) * 2 ^ (m + 2 + 5) * (2 * f : ℝ) ^ f *
          (L ^ (b * m) * L ^ (a * M))) / 16 := by ring
      _ ≤ L / 16 := by gcongr
  -- the defect term
  have hlog : Real.logb 2 (Real.exp 1 / η) = Real.logb 2 (Real.exp 1) + a * Real.logb 2 L := by
    rw [Real.logb_div (Real.exp_pos 1).ne' hη0.ne', hηdef, Real.logb_rpow_eq_mul_logb_of_pos hL0]
    ring
  have hhb := hb_le' η hη0 hη
  rw [hlog] at hhb
  have hhb0 : 0 ≤ hb η := by
    unfold hb
    exact div_nonneg (Real.binEntropy_nonneg hη0.le hη) (Real.log_pos one_lt_two).le
  set X := Real.logb 2 (Real.exp 1) + a * Real.logb 2 L with hX
  have hpow2 : L ^ (b * ((m + 1 : ℕ) : ℝ)) * η = L ^ (1 - a / 2) := by
    rw [hηdef, ← Real.rpow_add hL0]
    congr 1
    rw [← hD1]; push_cast; ring
  have hsplit : L ^ (1 - a / 2) * L ^ (a / 2) = L := by
    rw [← Real.rpow_add hL0, sub_add_cancel, Real.rpow_one]
  have c2 : 2 ^ (m + 2) * T ^ (m + 1) * hb η ≤ L / 16 := by
    calc _ ≤ 2 ^ (m + 2) * L ^ (b * ((m + 1 : ℕ) : ℝ)) * (η * X) := by
          have := hTpow (m + 1)
          gcongr
      _ = 2 ^ (m + 2) * X * (L ^ (b * ((m + 1 : ℕ) : ℝ)) * η) := by ring
      _ = 2 ^ (m + 2) * X * L ^ (1 - a / 2) := by rw [hpow2]
      _ ≤ L ^ (a / 2) / 16 * L ^ (1 - a / 2) := by
          gcongr
          rw [le_div_iff₀ (by norm_num)]
          calc 2 ^ (m + 2) * X * 16 = 2 ^ (m + 2 + 4) * X := by ring
            _ ≤ _ := h5
      _ = L / 16 := by rw [div_mul_eq_mul_div, mul_comm, hsplit]
  calc ((m + 2 : ℕ) : ℝ) * (2 * T) ^ (m + 1) / sigF (m + 2) f η + (2 * T) ^ (m + 2) * hb η
      = T * (((m + 2 : ℕ) : ℝ) * 2 ^ (m + 1) * T ^ m * (1 / sigF (m + 2) f η))
        + T * (2 ^ (m + 2) * T ^ (m + 1) * hb η) := by ring
    _ ≤ T * (L / 16) + T * (L / 16) := by gcongr
    _ = 1 / 8 * T * L := by ring

/-! ### Theorem D -/

theorem tendsto_logb_nat : Tendsto (fun n : ℕ => Real.logb 2 (n : ℝ)) atTop atTop :=
  (Real.tendsto_logb_atTop one_lt_two).comp tendsto_natCast_atTop_atTop

/-- **Theorem D, main part**, from Corollary 2 and Lemma 6.1. -/
theorem theoremD_of (h2 : Cor2Stmt) (h6 : Lemma61Stmt) (r f : ℕ) (hr : 2 ≤ r) (hf : r ≤ f)
    (F : Finset (Finset (Fin f))) (hF : IsUniform r F) :
    ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → ∀ H : Finset (Finset (Fin n)), IsUniform r H →
      ¬ HasInducedCopy r F H →
        ContainsK r ⌊Real.logb 2 n ^ expB' r (f.choose r)⌋₊ H ∨
        ContainsK r ⌊Real.logb 2 n ^ expB' r (f.choose r)⌋₊ (compl r H) := by
  have hev := (tendsto_logb_nat.eventually (ev_conds r f hr hf)).and
    ((eventually_ge_atTop (2 * f)).and (eventually_ge_atTop (r ^ 2)))
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp hev
  refine ⟨n₀, fun n hn H hH hHF => ?_⟩
  obtain ⟨⟨h1, h2', h3, h4, h5, h6'⟩, hn2f, hnr⟩ := hn₀ n hn
  set L := Real.logb 2 (n : ℝ) with hLdef
  set b := expB' r (f.choose r) with hbdef
  have hL0 : 0 < L := by linarith
  have hLb0 : 0 ≤ L ^ b := (Real.rpow_pos_of_pos hL0 _).le
  have htL : (⌊L ^ b⌋₊ : ℝ) ≤ L ^ b := Nat.floor_le hLb0
  have hnpos : (0 : ℝ) < n := by
    have : 0 < n := by nlinarith
    exact_mod_cast this
  have hsqrt : Real.sqrt n = (2 : ℝ) ^ (L / 2) := by
    rw [Real.sqrt_eq_rpow]
    conv_lhs => rw [← Real.rpow_logb two_pos (by norm_num) hnpos]
    rw [← Real.rpow_mul (by norm_num), ← hLdef]
    ring_nf
  refine core h2 h6 r f hr hf F hF n H hH hHF _ _ (Real.rpow_pos_of_pos hL0 _) h2' hn2f hnr
    ?_ ?_ ?_
  · exact Nat.le_floor (by exact_mod_cast h3)
  · rw [hsqrt, le_div_iff₀ (Real.exp_pos 1)]
    nlinarith [Real.exp_pos 1]
  · exact hyp_of r f hr hf L _ h1 (Nat.cast_nonneg _) htL (h2'.trans (by norm_num)) h5 h6'

/-! ### Ramsey consequences -/

theorem logb_nat_nonneg (n : ℕ) : 0 ≤ Real.logb 2 (n : ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · exact Real.logb_nonneg one_lt_two (by exact_mod_cast hn)

theorem logb_nat_mono {m n : ℕ} (h : m ≤ n) : Real.logb 2 (m : ℝ) ≤ Real.logb 2 (n : ℝ) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simpa using logb_nat_nonneg n
  · exact Real.logb_le_logb_of_le one_lt_two (by exact_mod_cast hm) (by exact_mod_cast h)

theorem bdd_of_logb_le {S : Set ℕ} {X : ℝ} (h : ∀ n ∈ S, Real.logb 2 (n : ℝ) ≤ X) :
    BddAbove S := by
  refine ⟨⌈(2 : ℝ) ^ X⌉₊, fun n hn => ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · exact Nat.zero_le _
  have : (n : ℝ) ≤ 2 ^ X :=
    (Real.logb_le_iff_le_rpow one_lt_two (by exact_mod_cast hpos)).mp (h n hn)
  exact_mod_cast this.trans (Nat.le_ceil _)

theorem logb_sSup_le {S : Set ℕ} {X : ℝ} (hX : 0 ≤ X) (hb : BddAbove S)
    (h : ∀ n ∈ S, Real.logb 2 (n : ℝ) ≤ X) : Real.logb 2 ((sSup S : ℕ) : ℝ) ≤ X := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp [csSup_empty, hX]
  · exact h _ (Nat.sSup_mem hne hb)

theorem logb_sSup_lt {S : Set ℕ} {X : ℝ} (hX : 0 < X) (hb : BddAbove S)
    (h : ∀ n ∈ S, Real.logb 2 (n : ℝ) < X) : Real.logb 2 ((sSup S : ℕ) : ℝ) < X := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp [csSup_empty, hX]
  · exact h _ (Nat.sSup_mem hne hb)

/-- **Theorem D, consequence**, from Corollary 2 and Lemma 6.1. -/
theorem theoremD_ramsey_of (h2 : Cor2Stmt) (h6 : Lemma61Stmt) (r f : ℕ) (hr : 2 ≤ r)
    (hf : r ≤ f) (F : Finset (Finset (Fin f))) (hF : IsUniform r F) :
    ∃ t₀ : ℕ, ∀ t, t₀ ≤ t → ∀ n, RamseyWitness r F t n →
      Real.logb 2 n < ((t : ℝ) + 1) ^ ((r : ℝ) - 1 - saveC' r (f.choose r)) := by
  have hM : 1 ≤ f.choose r := Nat.choose_pos hf
  have hb := expB_pos hr hM
  simp only [← inv_expB hr hM]
  obtain ⟨n₀, hn₀⟩ := theoremD_of h2 h6 r f hr hf F hF
  set b := expB' r (f.choose r) with hbdef
  have hev : ∀ᶠ t : ℕ in atTop, Real.logb 2 (n₀ : ℝ) < ((t : ℝ) + 1) ^ (1 / b) :=
    ((tendsto_rpow_atTop (one_div_pos.mpr hb)).comp
      (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)).eventually_gt_atTop _
  obtain ⟨t₀, ht₀⟩ := eventually_atTop.mp hev
  refine ⟨t₀, fun t ht n ⟨H, hH, hHF, hK1, hK2⟩ => ?_⟩
  rcases lt_or_ge n n₀ with hn | hn
  · exact (logb_nat_mono hn.le).trans_lt (ht₀ t ht)
  · set L := Real.logb 2 (n : ℝ)
    have hL0 : 0 ≤ L := logb_nat_nonneg n
    have hLb0 : 0 ≤ L ^ b := Real.rpow_nonneg hL0 _
    have hlt : ⌊L ^ b⌋₊ < t := by
      by_contra hle
      push Not at hle
      rcases hn₀ n hn H hH hHF with h | h
      · exact hK1 (containsK_mono hle h)
      · exact hK2 (containsK_mono hle h)
    have hLt : L ^ b < t := (Nat.floor_lt hLb0).mp hlt
    have hp : 0 < 1 / b := one_div_pos.mpr hb
    calc L = (L ^ b) ^ (1 / b) := by rw [one_div, Real.rpow_rpow_inv hL0 hb.ne']
      _ < (t : ℝ) ^ (1 / b) := Real.rpow_lt_rpow hLb0 hLt hp
      _ < ((t : ℝ) + 1) ^ (1 / b) := Real.rpow_lt_rpow (by positivity) (by linarith) hp

/-- **Theorem D, consequence via `ramseyR`**, from Corollary 2 and Lemma 6.1. -/
theorem theoremD_ramseyR_of (h2 : Cor2Stmt) (h6 : Lemma61Stmt) (r f : ℕ) (hr : 2 ≤ r)
    (hf : r ≤ f) (F : Finset (Finset (Fin f))) (hF : IsUniform r F) :
    ∃ t₀ : ℕ, ∀ t, t₀ ≤ t → BddAbove {n | RamseyWitness r F t n} ∧
      Real.logb 2 (ramseyR r F t) < ((t : ℝ) + 1) ^ ((r : ℝ) - 1 - saveC' r (f.choose r)) := by
  obtain ⟨t₀, h⟩ := theoremD_ramsey_of h2 h6 r f hr hf F hF
  refine ⟨t₀, fun t ht => ?_⟩
  have hbdd : BddAbove {n | RamseyWitness r F t n} :=
    bdd_of_logb_le fun n hn => (h t ht n hn).le
  exact ⟨hbdd, logb_sSup_lt (by positivity) hbdd (h t ht)⟩

/-! ### Theorem C -/

/-- If `f < r`, every r-graph on `≥ f` vertices contains an induced `F`, so witnesses are `< f`. -/
theorem witness_lt_of_lt {r f : ℕ} (hfr : f < r) (F : Finset (Finset (Fin f))) {t n : ℕ}
    (h : RamseyWitness r F t n) : n < f := by
  obtain ⟨H, -, hHF, -⟩ := h
  by_contra hnf
  push Not at hnf
  apply hHF
  refine ⟨Fin.castLEEmb hnf, fun e he => ?_⟩
  exfalso
  have := e.card_le_univ
  simp at this
  omega

/-- **Theorem C** (explicit form), from Corollary 2 and Lemma 6.1. -/
theorem theoremC_of (h2 : Cor2Stmt) (h6 : Lemma61Stmt) (r f : ℕ) (hr : 2 ≤ r)
    (F : Finset (Finset (Fin f))) (hF : IsUniform r F) (δ : ℝ) (hδ : 0 < δ) :
    ∃ t₀ : ℕ, ∀ t, t₀ ≤ t → ∀ n, RamseyWitness r F t n →
      Real.logb 2 n ≤ δ * (t : ℝ) ^ (r - 1) := by
  rcases lt_or_ge f r with hfr | hf
  · have hev : ∀ᶠ t : ℕ in atTop, Real.logb 2 (f : ℝ) ≤ δ * (t : ℝ) ^ (r - 1) :=
      (((tendsto_pow_atTop (by omega : r - 1 ≠ 0)).comp tendsto_natCast_atTop_atTop).const_mul_atTop
        hδ).eventually_ge_atTop _
    obtain ⟨t₀, ht₀⟩ := eventually_atTop.mp hev
    exact ⟨t₀, fun t ht n hn => (logb_nat_mono (witness_lt_of_lt hfr F hn).le).trans (ht₀ t ht)⟩
  · have hM : 1 ≤ f.choose r := Nat.choose_pos hf
    obtain ⟨t₀, h⟩ := theoremD_ramsey_of h2 h6 r f hr hf F hF
    have hp : 0 < (r : ℝ) - 1 - saveC' r (f.choose r) := by
      rw [← inv_expB hr hM]; exact one_div_pos.mpr (expB_pos hr hM)
    have hpq : (r : ℝ) - 1 - saveC' r (f.choose r) < (r : ℝ) - 1 := by
      linarith [saveC_pos hr hM]
    have hev := (tendsto_natCast_atTop_atTop.eventually (ev_rpow_le hp hpq hδ)).and
      (eventually_ge_atTop t₀)
    obtain ⟨t₁, ht₁⟩ := eventually_atTop.mp hev
    refine ⟨t₁, fun t ht n hn => ?_⟩
    obtain ⟨h1, h2⟩ := ht₁ t ht
    have hcast : (t : ℝ) ^ ((r : ℝ) - 1) = (t : ℝ) ^ (r - 1) := by
      rw [← Real.rpow_natCast, Nat.cast_sub (by omega), Nat.cast_one]
    rw [← hcast]
    exact (h t h2 n hn).le.trans h1

/-- **Theorem C** (filter form), from Corollary 2 and Lemma 6.1. -/
theorem theoremC_littleO_of (h2 : Cor2Stmt) (h6 : Lemma61Stmt) (r f : ℕ) (hr : 2 ≤ r)
    (F : Finset (Finset (Fin f))) (hF : IsUniform r F) :
    (∀ᶠ t in atTop, BddAbove {n | RamseyWitness r F t n}) ∧
      (fun t : ℕ => Real.logb 2 (ramseyR r F t)) =o[atTop] (fun t : ℕ => (t : ℝ) ^ (r - 1)) := by
  obtain ⟨t₁, h1⟩ := theoremC_of h2 h6 r f hr F hF 1 one_pos
  refine ⟨eventually_atTop.mpr ⟨t₁, fun t ht => bdd_of_logb_le (h1 t ht)⟩, ?_⟩
  rw [isLittleO_iff]
  intro c hc
  obtain ⟨t₀, h⟩ := theoremC_of h2 h6 r f hr F hF c hc
  filter_upwards [eventually_ge_atTop t₀, eventually_ge_atTop t₁] with t ht ht1
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (logb_nat_nonneg _),
    abs_of_nonneg (by positivity)]
  exact logb_sSup_le (by positivity) (bdd_of_logb_le (h1 t ht1)) (h t ht)

end P1
