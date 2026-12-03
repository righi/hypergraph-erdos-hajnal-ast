import P1Lean.Pattern.Defs

/-!
# Lemma 2.2 (Mubayi's pattern inequality), proof-v3 §2

* `P1.holder_sum` : Lemma 2.1 (Hölder via AM–GM), in unnormalized power form
  `(∑_y ∏_u g_u(y))^s ≤ ∏_u ∑_y g_u(y)^s`.
* `P1.copy_step` : the copying inequality (2.1), `ρ(J)^s ≤ ∏_u ρ(S_{i,u} J)`.
* `P1.iter_step` : iteration over classes.
* `P1.lemma22` : `ρ(J) ≤ ρ_full^{|J|/s^k}`.
-/

namespace P1

open Finset

set_option linter.unusedSectionVars false

/-! ### Lemma 2.1 -/

theorem holder_sum {ι : Type*} (Y : Finset ι) {s : ℕ} (hs : 1 ≤ s) (g : Fin s → ι → ℝ)
    (hg : ∀ u y, 0 ≤ g u y) :
    (∑ y ∈ Y, ∏ u, g u y) ^ s ≤ ∏ u, ∑ y ∈ Y, g u y ^ s := by
  have hs0 : s ≠ 0 := by omega
  by_cases h0 : ∃ u, ∑ y ∈ Y, g u y ^ s = 0
  · obtain ⟨u, hu⟩ := h0
    have hz : ∀ y ∈ Y, g u y = 0 := by
      intro y hy
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => pow_nonneg (hg u y) s)).1 hu y hy
      exact (pow_eq_zero_iff hs0).1 this
    have : ∑ y ∈ Y, ∏ u, g u y = 0 := Finset.sum_eq_zero fun y hy =>
      Finset.prod_eq_zero (Finset.mem_univ u) (hz y hy)
    rw [this, zero_pow hs0]
    exact Finset.prod_nonneg fun u _ => Finset.sum_nonneg fun y _ => pow_nonneg (hg u y) s
  · push Not at h0
    have hm0 : ∀ u, 0 < ∑ y ∈ Y, g u y ^ s := fun u =>
      lt_of_le_of_ne (Finset.sum_nonneg fun y _ => pow_nonneg (hg u y) s) (h0 u).symm
    let c : Fin s → ℝ := fun u => (∑ y ∈ Y, g u y ^ s) ^ ((s : ℝ)⁻¹)
    have hc0 : ∀ u, 0 < c u := fun u => Real.rpow_pos_of_pos (hm0 u) _
    have hcs : ∀ u, c u ^ s = ∑ y ∈ Y, g u y ^ s := fun u =>
      Real.rpow_inv_natCast_pow (hm0 u).le hs0
    have hpt : ∀ y, ∏ u, (g u y / c u) ≤ ∑ u, (s : ℝ)⁻¹ * (g u y / c u) ^ s := by
      intro y
      have hw : ∑ _u : Fin s, (s : ℝ)⁻¹ = 1 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp
      have := Real.geom_mean_le_arith_mean_weighted (Finset.univ : Finset (Fin s))
        (fun _ => (s : ℝ)⁻¹) (fun u => (g u y / c u) ^ s) (fun _ _ => by positivity) hw
        (fun u _ => pow_nonneg (div_nonneg (hg u y) (hc0 u).le) s)
      have e : ∀ u, ((g u y / c u) ^ s) ^ ((s : ℝ)⁻¹) = g u y / c u := fun u =>
        Real.pow_rpow_inv_natCast (div_nonneg (hg u y) (hc0 u).le) hs0
      simpa only [e] using this
    have hsum : ∑ y ∈ Y, ∏ u, (g u y / c u) ≤ 1 := by
      calc ∑ y ∈ Y, ∏ u, (g u y / c u) ≤ ∑ y ∈ Y, ∑ u, (s : ℝ)⁻¹ * (g u y / c u) ^ s :=
            Finset.sum_le_sum fun y _ => hpt y
        _ = ∑ u, (s : ℝ)⁻¹ * ((∑ y ∈ Y, g u y ^ s) / c u ^ s) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [← Finset.mul_sum, Finset.sum_div]
            simp only [div_pow]
        _ = ∑ _u : Fin s, (s : ℝ)⁻¹ := by
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [hcs, div_self (hm0 u).ne', mul_one]
        _ = 1 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp
    have hC : 0 < ∏ u, c u := Finset.prod_pos fun u _ => hc0 u
    have key : ∑ y ∈ Y, ∏ u, g u y ≤ ∏ u, c u := by
      have hprod : ∀ y, ∏ u, (g u y / c u) = (∏ u, g u y) / ∏ u, c u := fun y => by
        rw [Finset.prod_div_distrib]
      simp only [hprod, ← Finset.sum_div] at hsum
      rwa [div_le_one hC] at hsum
    calc (∑ y ∈ Y, ∏ u, g u y) ^ s ≤ (∏ u, c u) ^ s :=
          pow_le_pow_left₀ (Finset.sum_nonneg fun y _ => Finset.prod_nonneg fun u _ => hg u y)
            key s
      _ = ∏ u, ∑ y ∈ Y, g u y ^ s := by
          rw [← Finset.prod_pow]
          exact Finset.prod_congr rfl fun u _ => hcs u

/-! ### The copying step -/

section Copy

variable {α : Type*} [DecidableEq α] {k : ℕ} (V : Fin k → Finset α) (s : ℕ)
  (T : Finset (Fin k → α))

/-- Numerator of `ρ(J)`. -/
def cnt (J : Finset (Fin k → Fin s)) : ℕ :=
  (univ.filter fun X : Lists V s => J ⊆ patJ T X).card

theorem rhoJ_eq (J : Finset (Fin k → Fin s)) :
    rhoJ V s T J = (cnt V s T J : ℝ) / (Fintype.card (Lists V s) : ℝ) := rfl

/-- `S_{i,u} J = {a : a[i ↦ u] ∈ J}`. -/
def Sset {s : ℕ} (i : Fin k) (u : Fin s) (J : Finset (Fin k → Fin s)) :
    Finset (Fin k → Fin s) :=
  univ.filter fun a => Function.update a i u ∈ J

variable {V s}

/-- `N_w(Y)` for class `i` (depends on `X` only outside class `i`). -/
def Nset (J : Finset (Fin k → Fin s)) (X : Lists V s) (i : Fin k) (w : Fin s) :
    Finset ↥(V i) :=
  univ.filter fun v => ∀ a ∈ J, a i = w → xa (Function.update X i (fun _ => v)) a ∈ T

theorem xa_update_eq (X : Lists V s) (i : Fin k) (L : Fin s → ↥(V i)) (a : Fin k → Fin s) :
    xa (Function.update X i L) a = xa (Function.update X i (fun _ => L (a i))) a := by
  funext l
  by_cases h : l = i
  · subst h; simp [xa]
  · simp [xa, Function.update_of_ne h]

theorem xa_update_indep (X : Lists V s) (i : Fin k) (v : ↥(V i)) (a : Fin k → Fin s)
    (z : Fin s) :
    xa (Function.update X i (fun _ => v)) (Function.update a i z) =
      xa (Function.update X i (fun _ => v)) a := by
  funext l
  by_cases h : l = i
  · subst h; simp [xa]
  · simp [xa, Function.update_of_ne h]

theorem subset_iff_N (J : Finset (Fin k → Fin s)) (X : Lists V s) (i : Fin k)
    (L : Fin s → ↥(V i)) :
    J ⊆ patJ T (Function.update X i L) ↔ ∀ w, L w ∈ Nset T J X i w := by
  constructor
  · intro h w
    simp only [Nset, Finset.mem_filter, Finset.mem_univ, true_and]
    intro a ha haw
    have := h ha
    simp only [patJ, Finset.mem_filter, Finset.mem_univ, true_and] at this
    rw [xa_update_eq, haw] at this
    exact this
  · intro h a ha
    simp only [patJ, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [xa_update_eq]
    have := h (a i)
    simp only [Nset, Finset.mem_filter, Finset.mem_univ, true_and] at this
    exact this a ha rfl

theorem count_L (J : Finset (Fin k → Fin s)) (X : Lists V s) (i : Fin k) :
    (univ.filter fun L : Fin s → ↥(V i) => J ⊆ patJ T (Function.update X i L)).card =
      ∏ w, (Nset T J X i w).card := by
  have : (univ.filter fun L : Fin s → ↥(V i) => J ⊆ patJ T (Function.update X i L)) =
      Fintype.piFinset (fun w => Nset T J X i w) := by
    ext L
    simp [Fintype.mem_piFinset, subset_iff_N]
  rw [this, Fintype.card_piFinset]

theorem sum_update (f : Lists V s → ℝ) (i : Fin k) :
    ∑ X : Lists V s, ∑ L : Fin s → ↥(V i), f (Function.update X i L) =
      (Fintype.card (Fin s → ↥(V i)) : ℝ) * ∑ X, f X := by
  let e : (Lists V s × (Fin s → ↥(V i))) ≃ (Lists V s × (Fin s → ↥(V i))) :=
    { toFun := fun p => (Function.update p.1 i p.2, p.1 i)
      invFun := fun p => (Function.update p.1 i p.2, p.1 i)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  rw [← Fintype.sum_prod_type']
  have : ∀ p : Lists V s × (Fin s → ↥(V i)), f (Function.update p.1 i p.2) = f (e p).1 :=
    fun p => rfl
  rw [Fintype.sum_congr _ _ this, Equiv.sum_comp e (fun p => f p.1), Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [Finset.mul_sum]

theorem cnt_mul (J : Finset (Fin k → Fin s)) (i : Fin k) :
    (cnt V s T J : ℝ) * (Fintype.card (Fin s → ↥(V i)) : ℝ) =
      ∑ X : Lists V s, ∏ w, ((Nset T J X i w).card : ℝ) := by
  have h1 : (cnt V s T J : ℝ) = ∑ X : Lists V s, if J ⊆ patJ T X then (1 : ℝ) else 0 := by
    rw [cnt, Finset.sum_boole]
  rw [h1, mul_comm, ← sum_update]
  refine Finset.sum_congr rfl fun X _ => ?_
  rw [Finset.sum_boole, count_L]
  push_cast
  rfl

theorem N_S (J : Finset (Fin k → Fin s)) (X : Lists V s) (i : Fin k) (u w : Fin s) :
    Nset T (Sset i u J) X i w = Nset T J X i u := by
  ext v
  simp only [Nset, Sset, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h b hb hbu
    have := h (Function.update b i w) (by
      rw [Function.update_idem, ← hbu, Function.update_eq_self]; exact hb) (by simp)
    rwa [xa_update_indep] at this
  · intro h a ha haw
    have := h (Function.update a i u) ha (by simp)
    rwa [xa_update_indep] at this

/-- **Copying inequality (2.1)**: `ρ(J)^s ≤ ∏_u ρ(S_{i,u} J)`. -/
theorem copy_step (hs : 1 ≤ s) (hV : ∀ i, (V i).Nonempty) (J : Finset (Fin k → Fin s))
    (i : Fin k) :
    rhoJ V s T J ^ s ≤ ∏ u, rhoJ V s T (Sset i u J) := by
  have hcpos : (0 : ℝ) < (Fintype.card (Fin s → ↥(V i)) : ℝ) := by
    have : Nonempty (Fin s → ↥(V i)) := ⟨fun _ => ⟨(hV i).choose, (hV i).choose_spec⟩⟩
    exact_mod_cast Fintype.card_pos
  set c : ℝ := (Fintype.card (Fin s → ↥(V i)) : ℝ) with hc
  have h1 := holder_sum (Finset.univ : Finset (Lists V s)) hs
    (fun w X => ((Nset T J X i w).card : ℝ)) (fun _ _ => Nat.cast_nonneg _)
  have h2 : ∀ u, ∑ X : Lists V s, ((Nset T J X i u).card : ℝ) ^ s =
      (cnt V s T (Sset i u J) : ℝ) * c := by
    intro u
    rw [cnt_mul]
    refine Finset.sum_congr rfl fun X _ => ?_
    simp only [N_S, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← cnt_mul] at h1
  simp only [h2] at h1
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    mul_pow] at h1
  have h3 : (cnt V s T J : ℝ) ^ s ≤ ∏ u, (cnt V s T (Sset i u J) : ℝ) :=
    le_of_mul_le_mul_right h1 (pow_pos hcpos s)
  simp only [rhoJ_eq]
  rw [div_pow, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact div_le_div_of_nonneg_right h3 (pow_nonneg (Nat.cast_nonneg _) s)

end Copy

/-! ### Iteration over classes -/

section Iter

variable {α : Type*} [DecidableEq α] {k : ℕ} {V : Fin k → Finset α} {s : ℕ}
  {T : Finset (Fin k → α)}

/-- `J` with the coordinates in `P` frozen to `σ`. -/
def Jps (P : Finset (Fin k)) (σ : Fin k → Fin s) (J : Finset (Fin k → Fin s)) :
    Finset (Fin k → Fin s) :=
  univ.filter fun a => (fun m => if m ∈ P then σ m else a m) ∈ J

theorem S_Jps (P : Finset (Fin k)) (σ : Fin k → Fin s) (J : Finset (Fin k → Fin s))
    (i : Fin k) (hi : i ∉ P) (u : Fin s) :
    Sset i u (Jps P σ J) = Jps (insert i P) (Function.update σ i u) J := by
  ext a
  simp only [Sset, Jps, Finset.mem_filter, Finset.mem_univ, true_and]
  have : (fun m => if m ∈ P then σ m else Function.update a i u m) =
      (fun m => if m ∈ insert i P then Function.update σ i u m else a m) := by
    funext m
    by_cases h : m = i
    · subst h; simp [hi]
    · simp [h]
  rw [this]

/-- Number of `j ∈ J` agreeing with `σ` on `P`. -/
def cP (J : Finset (Fin k → Fin s)) (P : Finset (Fin k)) (σ : Fin k → Fin s) : ℕ :=
  (univ.filter fun j => j ∈ J ∧ ∀ m ∈ P, j m = σ m).card

theorem cP_split (J : Finset (Fin k → Fin s)) (P : Finset (Fin k)) (σ : Fin k → Fin s)
    (i : Fin k) (hi : i ∉ P) :
    ∑ u, cP J (insert i P) (Function.update σ i u) = cP J P σ := by
  rw [cP, Finset.card_eq_sum_card_fiberwise (f := fun j => j i) (t := univ)
    (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [cP, Finset.filter_filter]
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    forall_eq_or_imp, Function.update_self]
  constructor
  · rintro ⟨hj, hji, hP⟩
    refine ⟨⟨hj, fun m hm => ?_⟩, hji⟩
    have hmi : m ≠ i := fun h => hi (h ▸ hm)
    rw [hP m hm, Function.update_of_ne hmi]
  · rintro ⟨⟨hj, hP⟩, hji⟩
    refine ⟨hj, hji, fun m hm => ?_⟩
    have hmi : m ≠ i := fun h => hi (h ▸ hm)
    rw [hP m hm, Function.update_of_ne hmi]

theorem rhoJ_nonneg (J : Finset (Fin k → Fin s)) : 0 ≤ rhoJ V s T J := by
  rw [rhoJ]; positivity

theorem iter_step (hs : 1 ≤ s) (hV : ∀ i, (V i).Nonempty) (J : Finset (Fin k → Fin s)) :
    ∀ (ms : List (Fin k)) (P : Finset (Fin k)) (σ : Fin k → Fin s), ms.Nodup →
      (∀ m ∈ ms, m ∉ P) → (∀ m, m ∈ P ∨ m ∈ ms) →
      rhoJ V s T (Jps P σ J) ^ (s ^ ms.length) ≤ rhoFull V s T ^ cP J P σ := by
  intro ms
  induction ms with
  | nil =>
    intro P σ _ _ hcov
    have hP : ∀ m, m ∈ P := fun m => (hcov m).resolve_right (by simp)
    simp only [List.length_nil, pow_zero, pow_one]
    by_cases hσ : σ ∈ J
    · have e1 : Jps P σ J = univ := by
        ext a; simp [Jps, hP, hσ]
      have e2 : cP J P σ = 1 := by
        rw [cP, Finset.card_eq_one]
        refine ⟨σ, ?_⟩
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨_, h⟩; funext m; exact h m (hP m)
        · rintro rfl; exact ⟨hσ, fun _ _ => rfl⟩
      rw [e1, e2, pow_one]; rfl
    · have e1 : Jps P σ J = ∅ := by
        ext a; simp [Jps, hP, hσ]
      have e2 : cP J P σ = 0 := by
        rw [cP, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        rintro j - ⟨hj, h⟩
        have : j = σ := funext fun m => h m (hP m)
        exact hσ (this ▸ hj)
      rw [e1, e2, pow_zero]
      have hne : Nonempty (Lists V s) :=
        ⟨fun i _ => ⟨(hV i).choose, (hV i).choose_spec⟩⟩
      have hM : (0 : ℝ) < Fintype.card (Lists V s) := by exact_mod_cast Fintype.card_pos
      have hu : (univ.filter fun X : Lists V s => (∅ : Finset (Fin k → Fin s)) ⊆ patJ T X)
          = univ := by ext; simp
      rw [rhoJ, hu, Finset.card_univ, div_self hM.ne']
  | cons i ms ih =>
    intro P σ hnd hdisj hcov
    rw [List.nodup_cons] at hnd
    have hiP : i ∉ P := hdisj i (by simp)
    have hdisj' : ∀ m ∈ ms, m ∉ insert i P := by
      intro m hm
      rw [Finset.mem_insert, not_or]
      exact ⟨fun h => hnd.1 (h ▸ hm), hdisj m (by simp [hm])⟩
    have hcov' : ∀ m, m ∈ insert i P ∨ m ∈ ms := by
      intro m
      rcases hcov m with h | h
      · exact Or.inl (Finset.mem_insert_of_mem h)
      · rcases List.mem_cons.1 h with h | h
        · exact Or.inl (h ▸ Finset.mem_insert_self _ _)
        · exact Or.inr h
    have hc := copy_step T hs hV (Jps P σ J) i
    simp only [S_Jps P σ J i hiP] at hc
    rw [List.length_cons, pow_succ, mul_comm, pow_mul]
    calc (rhoJ V s T (Jps P σ J) ^ s) ^ (s ^ ms.length)
        ≤ (∏ u, rhoJ V s T (Jps (insert i P) (Function.update σ i u) J)) ^ (s ^ ms.length) :=
          pow_le_pow_left₀ (pow_nonneg (rhoJ_nonneg _) _) hc _
      _ = ∏ u, rhoJ V s T (Jps (insert i P) (Function.update σ i u) J) ^ (s ^ ms.length) :=
          (Finset.prod_pow _ _ _).symm
      _ ≤ ∏ u, rhoFull V s T ^ cP J (insert i P) (Function.update σ i u) :=
          Finset.prod_le_prod₀ (fun _ _ => pow_nonneg (rhoJ_nonneg _) _)
            (fun u _ => ih (insert i P) (Function.update σ i u) hnd.2 hdisj' hcov')
      _ = rhoFull V s T ^ cP J P σ := by
          rw [Finset.prod_pow_eq_pow_sum, cP_split J P σ i hiP]

end Iter

/-! ### Lemma 2.2 -/

theorem lemma22 : Lemma22Stmt := by
  intro α _ k s N V hs hN hV T _ _ J
  have hVne : ∀ i, (V i).Nonempty := fun i => Finset.card_pos.1 (by rw [hV i]; omega)
  let σ0 : Fin k → Fin s := fun _ => ⟨0, hs⟩
  have h := iter_step (T := T) hs hVne J (List.finRange k) ∅ σ0 (List.nodup_finRange k)
    (by simp) (fun m => Or.inr (List.mem_finRange m))
  have e1 : Jps (∅ : Finset (Fin k)) σ0 J = J := by ext a; simp [Jps]
  have e2 : cP J (∅ : Finset (Fin k)) σ0 = J.card := by
    rw [cP]; congr 1; ext j; simp
  rw [e1, e2, List.length_finRange] at h
  have hsk : s ^ k ≠ 0 := pow_ne_zero _ (by omega)
  have hR : 0 ≤ rhoFull V s T := rhoJ_nonneg _
  calc rhoJ V s T J = (rhoJ V s T J ^ (s ^ k)) ^ (((s ^ k : ℕ) : ℝ)⁻¹) :=
        (Real.pow_rpow_inv_natCast (rhoJ_nonneg _) hsk).symm
    _ ≤ (rhoFull V s T ^ J.card) ^ (((s ^ k : ℕ) : ℝ)⁻¹) :=
        Real.rpow_le_rpow (pow_nonneg (rhoJ_nonneg _) _) h (by positivity)
    _ = rhoFull V s T ^ ((J.card : ℝ) / (s : ℝ) ^ k) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hR, div_eq_mul_inv]
        push_cast
        rfl

end P1
