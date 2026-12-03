import P1Lean.Defs

/-!
# Lemma 6.1 (counting embedding lemma), §6.1 of proof-v3.md

Proved without `sorry`. The main theorems `P1.lemma61'` and `P1.lemma61_count'` state exactly
the specifications `P1.Spec.lemma61` and `P1.Spec.lemma61_count` of `Statements.lean` (unfolded).

Proof structure (following the paper):
* `L61.exists_parts`: disjoint parts `U_1,…,U_f` of size `m = ⌊n/f⌋`.
* `L61.Zset U A S`: tuples `x ∈ ∏ U_i` with `x(e) ∈ A_e` for all `e ∈ S`.
* `L61.simplices_polyad` (fibre claim (α)): for fixed outside coordinates `w`, the restrictions to
  `e` of the fibre are exactly the simplices of an explicit k-partite (k−1)-graph `polyad`.
* `L61.step` (claim (β)): `ρ(|Z_S| − ε n^f) ≤ |Z_{S ∪ {e}}|`.
* `L61.iterate`: `|Z_S| ≥ ρ^{|S|}|Z_∅| − 2ρ ε n^f` (uses `ρ ≤ 1/2`).
-/

namespace P1

open Finset

namespace L61

variable {α : Type*} [DecidableEq α]

lemma eq_of_mem_classes {k : ℕ} {V : Fin k → Finset α} (hV : PairwiseDisjointClasses V)
    {a : α} {i j : Fin k} (hi : a ∈ V i) (hj : a ∈ V j) : i = j := by
  by_contra h
  exact Finset.disjoint_left.mp (hV h) hi hj

lemma injective_of_mem {k : ℕ} {V : Fin k → Finset α} (hV : PairwiseDisjointClasses V)
    {v : Fin k → α} (hv : v ∈ Fintype.piFinset V) : Function.Injective v := by
  rw [Fintype.mem_piFinset] at hv
  intro i j hij
  exact eq_of_mem_classes hV (hv i) (by rw [hij]; exact hv j)

lemma erase_image_eq {k : ℕ} {V : Fin k → Finset α} (hV : PairwiseDisjointClasses V)
    {v v' : Fin k → α} (hv : v ∈ Fintype.piFinset V) (hv' : v' ∈ Fintype.piFinset V)
    {t t' : Fin k} (h : (univ.erase t').image v' = (univ.erase t).image v) :
    t' = t ∧ ∀ s, s ≠ t → v' s = v s := by
  rw [Fintype.mem_piFinset] at hv hv'
  have key : ∀ s, s ≠ t → ∃ s', s' ≠ t' ∧ v' s' = v s := by
    intro s hs
    have : v s ∈ (univ.erase t).image v := mem_image.mpr ⟨s, by simp [hs], rfl⟩
    rw [← h] at this
    obtain ⟨s', hs', he⟩ := mem_image.mp this
    exact ⟨s', by simpa using hs', he⟩
  have htt : t' = t := by
    by_contra hne
    obtain ⟨s', hs', he⟩ := key t' hne
    exact hs' (eq_of_mem_classes hV (hv' s') (by rw [he]; exact hv t'))
  refine ⟨htt, fun s hs => ?_⟩
  obtain ⟨s', hs', he⟩ := key s hs
  have : s' = s := eq_of_mem_classes hV (hv' s') (by rw [he]; exact hv s)
  subst this
  exact he

variable {f k : ℕ}

/-- `Z_S`: tuples `x ∈ ∏ U_i` with `x(e) ∈ A e` for every `e ∈ S`. -/
def Zset (U : Fin f → Finset α) (A : Finset (Fin f) → Finset (Finset α))
    (S : Finset (Finset (Fin f))) : Finset (Fin f → α) :=
  (Fintype.piFinset U).filter fun x => ∀ l ∈ S, l.image x ∈ A l

variable {e : Finset (Fin f)}

/-- The coordinate map `Fin k → e ⊆ Fin f`. -/
def sig (g : Fin k ≃ {i // i ∈ e}) : Fin k → Fin f := fun t => (g t).1

/-- Glue outside coordinates `w` and inside coordinates `v`. -/
def comb (g : Fin k ≃ {i // i ∈ e}) (w : {i // i ∉ e} → α) (v : Fin k → α) : Fin f → α :=
  fun i => if h : i ∈ e then v (g.symm ⟨i, h⟩) else w ⟨i, h⟩

/-- Outside coordinates. -/
def proj (e : Finset (Fin f)) (x : Fin f → α) : {i // i ∉ e} → α := fun i => x i.1

section g
variable (g : Fin k ≃ {i // i ∈ e})

lemma sig_mem (t : Fin k) : sig g t ∈ e := (g t).2

lemma sig_symm (i : Fin f) (h : i ∈ e) : sig g (g.symm ⟨i, h⟩) = i := by simp [sig]

lemma symm_sig (t : Fin k) : g.symm ⟨sig g t, sig_mem g t⟩ = t := by simp [sig]

lemma sig_inj : Function.Injective (sig g) := by
  intro a b h
  exact g.injective (Subtype.ext h)

lemma comb_sig (w : {i // i ∉ e} → α) (v : Fin k → α) (t : Fin k) :
    comb g w v (sig g t) = v t := by
  unfold comb
  rw [dif_pos (sig_mem g t), symm_sig]

lemma comb_proj {w : {i // i ∉ e} → α} {x : Fin f → α} (hx : proj e x = w) :
    comb g w (x ∘ sig g) = x := by
  funext i
  by_cases h : i ∈ e
  · simp only [comb, h, dif_pos, Function.comp, sig_symm]
  · subst hx
    simp [comb, h, proj]

lemma proj_comb (w : {i // i ∉ e} → α) (v : Fin k → α) : proj e (comb g w v) = w := by
  funext i
  simp [proj, comb, i.2]

lemma image_sig : univ.image (sig g) = e := by
  ext i
  constructor
  · intro hi
    obtain ⟨t, -, rfl⟩ := mem_image.mp hi
    exact sig_mem g t
  · intro hi
    exact mem_image.mpr ⟨g.symm ⟨i, hi⟩, mem_univ _, sig_symm g i hi⟩

lemma image_comp_sig (x : Fin f → α) : univ.image (x ∘ sig g) = e.image x := by
  rw [← Finset.image_image, image_sig]

/-- The classes `(U_i)_{i ∈ e}`, indexed by `Fin k`. -/
def Vcl (U : Fin f → Finset α) : Fin k → Finset α := fun t => U (sig g t)

/-- The fibre polyad `P(w)`. -/
def polyad (U : Fin f → Finset α) (A : Finset (Fin f) → Finset (Finset α))
    (S : Finset (Finset (Fin f))) (w : {i // i ∉ e} → α) : Finset (Finset α) :=
  ((univ ×ˢ Fintype.piFinset (Vcl g U)).filter fun p : Fin k × (Fin k → α) =>
      (∀ i : {i // i ∉ e}, w i ∈ U i.1) ∧
      ∀ l ∈ S, sig g p.1 ∉ l → l.image (comb g w p.2) ∈ A l).image
    fun p => (univ.erase p.1).image p.2

variable {U : Fin f → Finset α} (hU : PairwiseDisjointClasses U)
include hU

lemma Vcl_disjoint : PairwiseDisjointClasses (Vcl g U) :=
  fun _ _ hab => hU (fun h => hab (sig_inj g h))

lemma polyad_partite (A : Finset (Fin f) → Finset (Finset α))
    (S : Finset (Finset (Fin f))) (w : {i // i ∉ e} → α) :
    IsPartiteGraph k (Vcl g U) (polyad g U A S w) := by
  intro s hs
  obtain ⟨⟨t, v⟩, hp, rfl⟩ := mem_image.mp hs
  have hv : v ∈ Fintype.piFinset (Vcl g U) := (mem_product.mp (mem_filter.mp hp).1).2
  have hinj := injective_of_mem (Vcl_disjoint g hU) hv
  refine ⟨?_, ?_, ?_⟩
  · rw [card_image_of_injective _ hinj, card_erase_of_mem (mem_univ _), card_univ,
      Fintype.card_fin]
  · intro x hx
    obtain ⟨j, -, rfl⟩ := mem_image.mp hx
    exact ⟨j, Fintype.mem_piFinset.mp hv j⟩
  · intro i
    calc (((univ.erase t).image v) ∩ Vcl g U i).card ≤ ({v i} : Finset α).card := by
          apply card_le_card
          intro y hy
          obtain ⟨hy1, hy2⟩ := mem_inter.mp hy
          obtain ⟨j, -, rfl⟩ := mem_image.mp hy1
          rw [eq_of_mem_classes (Vcl_disjoint g hU) (Fintype.mem_piFinset.mp hv j) hy2]
          exact mem_singleton_self _
      _ = 1 := card_singleton _

/-- **Fibre claim (α).** -/
theorem simplices_polyad (hk : 0 < k) (A : Finset (Fin f) → Finset (Finset α))
    (S : Finset (Finset (Fin f))) (he : e.card = k) (hS : ∀ l ∈ S, l.card = k ∧ l ≠ e)
    (w : {i // i ∉ e} → α) :
    simplices (Vcl g U) (polyad g U A S w) =
      ((Zset U A S).filter fun x => proj e x = w).image (fun x => x ∘ sig g) := by
  ext v
  constructor
  · intro hv
    simp only [simplices, mem_filter] at hv
    obtain ⟨hvV, hP⟩ := hv
    refine mem_image.mpr ⟨comb g w v, ?_, funext (comb_sig g w v)⟩
    obtain ⟨⟨t0, v0⟩, hp0, -⟩ := mem_image.mp (hP ⟨0, hk⟩)
    have hw := (mem_filter.mp hp0).2.1
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨?_, ?_⟩, proj_comb g w v⟩
    · refine Fintype.mem_piFinset.mpr fun i => ?_
      by_cases h : i ∈ e
      · have := Fintype.mem_piFinset.mp hvV (g.symm ⟨i, h⟩)
        simp only [Vcl, sig_symm] at this
        simpa [comb, h] using this
      · simpa [comb, h] using hw ⟨i, h⟩
    · intro l hl
      obtain ⟨hlc, hle⟩ := hS l hl
      have hns : ¬ e ⊆ l := fun hsub => hle (eq_of_subset_of_card_le hsub (by rw [hlc, he])).symm
      obtain ⟨i, hie, hil⟩ := not_subset.mp hns
      obtain ⟨⟨t', v'⟩, hp, heq⟩ := mem_image.mp (hP (g.symm ⟨i, hie⟩))
      obtain ⟨hpm, -, hcond⟩ := mem_filter.mp hp
      have hv' : v' ∈ Fintype.piFinset (Vcl g U) := (mem_product.mp hpm).2
      obtain ⟨htt, hagree⟩ := erase_image_eq (Vcl_disjoint g hU) hvV hv' heq
      simp only at htt
      subst htt
      have hc := hcond l hl (by simp only; rw [sig_symm]; exact hil)
      have hcongr : l.image (comb g w v) = l.image (comb g w v') := by
        apply image_congr
        intro j hjl
        by_cases hj : j ∈ e
        · simp only [comb, hj, dif_pos]
          refine (hagree _ ?_).symm
          intro h
          have := congrArg (sig g) h
          rw [sig_symm, sig_symm] at this
          exact hil (this ▸ hjl)
        · simp [comb, hj]
      rw [hcongr]
      exact hc
  · intro hv
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hv
    obtain ⟨hxZ, hpx⟩ := mem_filter.mp hx
    obtain ⟨hxU, hxc⟩ := mem_filter.mp hxZ
    have hxU' := Fintype.mem_piFinset.mp hxU
    refine mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun t => hxU' (sig g t), fun t => ?_⟩
    refine mem_image.mpr ⟨(t, x ∘ sig g), mem_filter.mpr ⟨?_, ?_, ?_⟩, rfl⟩
    · exact mem_product.mpr ⟨mem_univ _, Fintype.mem_piFinset.mpr fun t => hxU' (sig g t)⟩
    · intro i
      rw [← hpx]
      exact hxU' i.1
    · intro l hl _
      simp only
      rw [comb_proj g hpx]
      exact hxc l hl

end g

/-- **Claim (β)**: one step of the counting. -/
theorem step [Fintype α] (hk : 0 < k) {U : Fin f → Finset α} (hU : PairwiseDisjointClasses U)
    (A : Finset (Fin f) → Finset (Finset α)) (S : Finset (Finset (Fin f)))
    (e : Finset (Fin f)) (he : e.card = k) (hS : ∀ l ∈ S, l.card = k ∧ l ≠ e)
    (ε ρ : ℝ) (hε : 0 ≤ ε) (hρ : 0 ≤ ρ) (hd : IsDense k ε ρ (A e)) :
    ρ * (((Zset U A S).card : ℝ) - ε * (Fintype.card α : ℝ) ^ f) ≤
      ((Zset U A (insert e S)).card : ℝ) := by
  set n := Fintype.card α
  set g : Fin k ≃ {i // i ∈ e} := (e.orderIsoOfFin he).toEquiv
  set Z := Zset U A S
  set Q : (Fin f → α) → Prop := fun x => e.image x ∈ A e
  have hZ' : Zset U A (insert e S) = Z.filter Q := by
    ext x
    simp only [Zset, Z, Q, mem_filter, forall_mem_insert]
    tauto
  rw [hZ']
  have h1 := card_eq_sum_card_fiberwise (f := proj e) (s := Z) (t := univ)
    (fun _ _ => mem_coe.mpr (mem_univ _))
  have h2 := card_eq_sum_card_fiberwise (f := proj e) (s := Z.filter Q) (t := univ)
    (fun _ _ => mem_coe.mpr (mem_univ _))
  have hfib : ∀ w : {i // i ∉ e} → α,
      ρ * (((Z.filter fun x => proj e x = w).card : ℝ) - ε * (n : ℝ) ^ k) ≤
        (((Z.filter Q).filter fun x => proj e x = w).card : ℝ) := by
    intro w
    set fib := Z.filter fun x => proj e x = w
    have hsimp := simplices_polyad g hU hk A S he hS w
    have hinj : Set.InjOn (fun x => x ∘ sig g) (fib : Set (Fin f → α)) := by
      intro x hx y hy hxy
      have hxy' : x ∘ sig g = y ∘ sig g := hxy
      rw [← comb_proj g (mem_filter.mp hx).2, ← comb_proj g (mem_filter.mp hy).2, hxy']
    have hc1 : (simplices (Vcl g U) (polyad g U A S w)).card = fib.card := by
      rw [hsimp, card_image_of_injOn hinj]
    have hfQ : (Z.filter Q).filter (fun x => proj e x = w) = fib.filter Q := by
      ext x
      simp only [fib, mem_filter]
      tauto
    have hc2 : ((simplices (Vcl g U) (polyad g U A S w)).filter
        fun v => univ.image v ∈ A e).card = ((Z.filter Q).filter fun x => proj e x = w).card := by
      rw [hsimp, filter_image, hfQ]
      have : (fib.filter fun a => univ.image (a ∘ sig g) ∈ A e) = fib.filter Q := by
        apply filter_congr
        intro x _
        simp only [Q]
        rw [image_comp_sig]
      rw [this, card_image_of_injOn (hinj.mono (coe_subset.mpr (filter_subset _ _)))]
    have hnk : (0 : ℝ) ≤ ε * (n : ℝ) ^ k := by positivity
    by_cases hbig : ε * (n : ℝ) ^ k ≤ (fib.card : ℝ)
    · have := hd (Vcl g U) (Vcl_disjoint g hU) _ (polyad_partite g hU A S w)
        (by rw [hc1]; exact hbig)
      rw [hc1, hc2] at this
      nlinarith [mul_nonneg hρ hnk]
    · push_neg at hbig
      have : ρ * ((fib.card : ℝ) - ε * (n : ℝ) ^ k) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hρ (by linarith)
      exact this.trans (Nat.cast_nonneg _)
  have hkf : k ≤ f := by
    have := card_le_univ e
    rw [he, Fintype.card_fin] at this
    exact this
  have hcardW : (Fintype.card ({i // i ∉ e} → α) : ℝ) * (n : ℝ) ^ k = (n : ℝ) ^ f := by
    rw [Fintype.card_fun]
    have : Fintype.card {i // i ∉ e} = f - k := by simp [Fintype.card_subtype_compl, he]
    rw [this]
    push_cast
    rw [← pow_add, Nat.sub_add_cancel hkf]
  have hsum := Finset.sum_le_sum (s := (univ : Finset ({i // i ∉ e} → α))) (fun w _ => hfib w)
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, card_univ]
    at hsum
  rw [h1, h2]
  push_cast
  calc ρ * (∑ w, ((Z.filter fun x => proj e x = w).card : ℝ) - ε * (n : ℝ) ^ f)
      = ρ * (∑ w, ((Z.filter fun x => proj e x = w).card : ℝ) -
          (Fintype.card ({i // i ∉ e} → α) : ℝ) * (ε * (n : ℝ) ^ k)) := by
        rw [← hcardW]; ring
    _ ≤ _ := hsum

/-- Iteration: `|Z_S| ≥ ρ^{|S|} |Z_∅| − 2ρ ε n^f`. -/
theorem iterate [Fintype α] (hk : 0 < k) {U : Fin f → Finset α} (hU : PairwiseDisjointClasses U)
    (A : Finset (Fin f) → Finset (Finset α)) (ε ρ : ℝ) (hε : 0 ≤ ε) (hρ0 : 0 ≤ ρ)
    (hρ : ρ ≤ 1 / 2) (hd : ∀ e : Finset (Fin f), e.card = k → IsDense k ε ρ (A e)) :
    ∀ S ⊆ powersetCard k (univ : Finset (Fin f)),
      ρ ^ S.card * ((Fintype.piFinset U).card : ℝ) -
          2 * ρ * (ε * (Fintype.card α : ℝ) ^ f) ≤ ((Zset U A S).card : ℝ) := by
  have hE : 0 ≤ ε * (Fintype.card α : ℝ) ^ f := by positivity
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro _
    have : Zset U A ∅ = Fintype.piFinset U := by simp [Zset]
    rw [this]
    simp only [card_empty, pow_zero, one_mul]
    nlinarith [mul_nonneg hρ0 hE]
  | insert e S heS ih =>
    intro hsub
    have he : e.card = k := (mem_powersetCard.mp (hsub (mem_insert_self _ _))).2
    have ih' := ih ((subset_insert _ _).trans hsub)
    have hS : ∀ l ∈ S, l.card = k ∧ l ≠ e := fun l hl =>
      ⟨(mem_powersetCard.mp (hsub (mem_insert_of_mem hl))).2, fun h => heS (h ▸ hl)⟩
    have hst := step hk hU A S e he hS ε ρ hε hρ0 (hd e he)
    rw [card_insert_of_notMem heS, pow_succ]
    have h3 := mul_le_mul_of_nonneg_left ih' hρ0
    have h4 : 0 ≤ ρ * (ε * (Fintype.card α : ℝ) ^ f) * (1 - 2 * ρ) :=
      mul_nonneg (mul_nonneg hρ0 hE) (by linarith)
    nlinarith [h3, hst, h4]

/-- Disjoint parts of size `⌊n/f⌋`. -/
lemma exists_parts [Fintype α] (f : ℕ) (hf : 1 ≤ f) (hn : 2 * f ≤ Fintype.card α) :
    ∃ U : Fin f → Finset α, PairwiseDisjointClasses U ∧
      ∀ i, (U i).card = Fintype.card α / f := by
  set n := Fintype.card α
  set m := n / f
  have hm : 1 ≤ m := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have hfm : f * m ≤ n := Nat.mul_div_le n f
  have hlt : ∀ (i : Fin f) (r : Fin m), i.val * m + r.val < n := by
    intro i r
    have h1 := r.2
    have h2 : (i.val + 1) * m ≤ f * m := Nat.mul_le_mul_right _ i.2
    rw [add_mul, one_mul] at h2
    linarith
  refine ⟨fun i => univ.image fun r : Fin m =>
    (Fintype.equivFin α).symm ⟨i.val * m + r.val, hlt i r⟩, ?_, ?_⟩
  · intro i j hij
    rw [Finset.disjoint_left]
    intro a ha hb
    obtain ⟨r, -, rfl⟩ := mem_image.mp ha
    obtain ⟨r', -, h⟩ := mem_image.mp hb
    have h' := (Fintype.equivFin α).symm.injective h
    simp only [Fin.mk.injEq] at h'
    have key : ∀ (i : Fin f) (r : Fin m), (i.val * m + r.val) / m = i.val := fun i r => by
      rw [add_comm, Nat.add_mul_div_right _ _ (by omega : 0 < m), Nat.div_eq_of_lt r.2, zero_add]
    apply hij
    apply Fin.ext
    rw [← key i r, ← key j r', h']
  · intro i
    rw [card_image_of_injective, card_univ, Fintype.card_fin]
    intro r r' h
    have h' := (Fintype.equivFin α).symm.injective h
    simp only [Fin.mk.injEq, add_right_inj] at h'
    exact Fin.ext h'

end L61

open L61 in
/-- **Lemma 6.1, counting part.** States exactly `P1.Spec.lemma61_count` (unfolded). -/
theorem lemma61_count' (k f : ℕ) (hk : 2 ≤ k) (hf : 1 ≤ f) (F : Finset (Finset (Fin f)))
    (hF : IsUniform k F) (ρ : ℝ) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 2)
    {α : Type*} [DecidableEq α] [Fintype α] (H : Finset (Finset α)) (hH : IsUniform k H)
    (hn : 2 * f ≤ Fintype.card α)
    (hdH : IsDense k (ρ ^ (f.choose k) * ((2 * f : ℝ) ^ f)⁻¹ / 4) ρ H)
    (hdHc : IsDense k (ρ ^ (f.choose k) * ((2 * f : ℝ) ^ f)⁻¹ / 4) ρ (compl k H)) :
    ρ ^ (f.choose k) / 2 * ((Fintype.card α : ℝ) / (2 * f)) ^ f
      ≤ ({φ : Fin f ↪ α | IsInducedCopy k F H φ}.ncard : ℝ) := by
  set n := Fintype.card α
  obtain ⟨U, hU, hUc⟩ := exists_parts f hf hn
  set m := n / f
  set ε : ℝ := ρ ^ (f.choose k) * ((2 * f : ℝ) ^ f)⁻¹ / 4
  set A : Finset (Fin f) → Finset (Finset α) := fun e => if e ∈ F then H else compl k H
  have hd : ∀ e : Finset (Fin f), e.card = k → IsDense k ε ρ (A e) := by
    intro e _
    by_cases h : e ∈ F
    · simp only [A, h, if_true]; exact hdH
    · simp only [A, h, if_false]; exact hdHc
  have hε : 0 ≤ ε := by positivity
  have hit := iterate (by omega) hU A ε ρ hε hρ0.le hρ hd _ subset_rfl
  rw [card_powersetCard, card_univ, Fintype.card_fin, Fintype.card_piFinset] at hit
  simp only [hUc, prod_const, card_univ, Fintype.card_fin] at hit
  set Zf := Zset U A (powersetCard k (univ : Finset (Fin f)))
  have hmem : ∀ x ∈ Zf, Function.Injective x ∧
      ∀ e : Finset (Fin f), e.card = k → (e ∈ F ↔ e.image x ∈ H) := by
    intro x hx
    obtain ⟨hxU, hxc⟩ := mem_filter.mp hx
    refine ⟨injective_of_mem hU hxU, fun e he => ?_⟩
    have := hxc e (mem_powersetCard.mpr ⟨subset_univ _, he⟩)
    by_cases heF : e ∈ F
    · simp only [A, heF, if_true] at this
      exact ⟨fun _ => this, fun _ => heF⟩
    · simp only [A, heF, if_false, compl, mem_sdiff] at this
      exact ⟨fun h => absurd h heF, fun h => absurd h this.2⟩
  have hle : (Zf.card : ℝ) ≤ ({φ : Fin f ↪ α | IsInducedCopy k F H φ}.ncard : ℝ) := by
    set T : Set (Fin f ↪ α) := {φ | ⇑φ ∈ Zf}
    have himg : (DFunLike.coe '' T : Set (Fin f → α)) = ↑Zf := by
      ext x
      constructor
      · rintro ⟨φ, hφ, rfl⟩
        exact hφ
      · intro hx
        exact ⟨⟨x, (hmem x hx).1⟩, hx, rfl⟩
    have hT : T.ncard = Zf.card := by
      rw [← Set.ncard_image_of_injective T DFunLike.coe_injective, himg, Set.ncard_coe_finset]
    have hsub : T ⊆ {φ : Fin f ↪ α | IsInducedCopy k F H φ} := by
      intro φ hφ e he
      rw [Finset.map_eq_image]
      exact (hmem _ hφ).2 e he
    rw [← hT]
    exact_mod_cast Set.ncard_le_ncard hsub (Set.toFinite _)
  refine le_trans ?_ hle
  refine le_trans ?_ hit
  -- arithmetic
  have hf0 : (0 : ℝ) < f := by exact_mod_cast hf
  have hmN : n ≤ m * (2 * f) := by
    have h1 : f * m + n % f = n := Nat.div_add_mod n f
    have h2 := Nat.mod_lt n (by omega : 0 < f)
    have hm : 1 ≤ m := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    have h3 : f ≤ f * m := Nat.le_mul_of_pos_right _ hm
    nlinarith
  have hmR : (n : ℝ) / (2 * f) ≤ (m : ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    exact_mod_cast hmN
  set a : ℝ := ((n : ℝ) / (2 * f)) ^ f
  have ha : 0 ≤ a := by positivity
  have hma : a ≤ (m : ℝ) ^ f := pow_le_pow_left₀ (by positivity) hmR f
  have hεn : ε * (n : ℝ) ^ f = ρ ^ (f.choose k) * a / 4 := by
    simp only [ε, a, div_pow]
    ring
  have hρM : 0 ≤ ρ ^ (f.choose k) := by positivity
  push_cast
  rw [hεn]
  have h5 := mul_le_mul_of_nonneg_left hma hρM
  have h6 : 0 ≤ ρ ^ (f.choose k) * a := mul_nonneg hρM ha
  nlinarith [mul_nonneg h6 (by linarith : (0 : ℝ) ≤ 1 - 2 * ρ)]

/-- **Lemma 6.1, existence part.** States exactly `P1.Spec.lemma61` (unfolded). -/
theorem lemma61' (k f : ℕ) (hk : 2 ≤ k) (hf : 1 ≤ f) (F : Finset (Finset (Fin f)))
    (hF : IsUniform k F) (ρ : ℝ) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 2)
    {α : Type*} [DecidableEq α] [Fintype α] (H : Finset (Finset α)) (hH : IsUniform k H)
    (hn : 2 * f ≤ Fintype.card α)
    (hdH : IsDense k (ρ ^ (f.choose k) * ((2 * f : ℝ) ^ f)⁻¹ / 4) ρ H)
    (hdHc : IsDense k (ρ ^ (f.choose k) * ((2 * f : ℝ) ^ f)⁻¹ / 4) ρ (compl k H)) :
    HasInducedCopy k F H := by
  have hc := lemma61_count' k f hk hf F hF ρ hρ0 hρ H hH hn hdH hdHc
  have hpos : 0 < ρ ^ (f.choose k) / 2 * ((Fintype.card α : ℝ) / (2 * f)) ^ f := by
    have : (0 : ℝ) < Fintype.card α := by exact_mod_cast (by omega : 0 < Fintype.card α)
    have : (0 : ℝ) < f := by exact_mod_cast hf
    positivity
  have hne : {φ : Fin f ↪ α | IsInducedCopy k F H φ}.ncard ≠ 0 := by
    intro h
    rw [h, Nat.cast_zero] at hc
    linarith
  obtain ⟨φ, hφ⟩ := Set.nonempty_of_ncard_ne_zero hne
  exact ⟨φ, hφ⟩

end P1
