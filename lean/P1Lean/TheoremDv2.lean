import P1Lean.TheoremD
import P1Lean.StatementsV2
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Theorem D, part (D-v2): the explicit bound from Corollary 2 and Lemma 6.1

Same route as part (D-v1) (`TheoremD.lean`, unchanged and reused): Lemma 6.1 + density dichotomy +
padding + Corollary 2, packaged in v1's `core`. The only new ingredient is the choice of the
density parameter as a function of `t`:

  `ρ = (t·log₂ t)^{−1/(M+1)}`,

and the verification of the hypotheses of `core` from `log₂ n ≥ K·T(t)` and the admissibility
condition `t log₂ t ≥ 2^{M+1}` (which is exactly `ρ ≤ 1/2`).

Corollary 2 and Lemma 6.1 enter as the hypotheses `Cor2Stmt`, `Lemma61Stmt` of v1.
-/

namespace P1

open Finset Filter

/-- `K = r·2^{r+5}·(2f)^f`. -/
noncomputable def constKv2 (r f : ℕ) : ℝ := (r : ℝ) * 2 ^ (r + 5) * (2 * f : ℝ) ^ f

/-- `T(t) = t^{r−1−1/(M+1)}·(log₂ t)^{M/(M+1)}`. -/
noncomputable def boundTv2 (r M t : ℕ) : ℝ :=
  (t : ℝ) ^ ((r : ℝ) - 1 - 1 / ((M : ℝ) + 1)) * Real.logb 2 t ^ ((M : ℝ) / ((M : ℝ) + 1))

/-- `ρ = (t·log₂ t)^{−1/(M+1)}`. -/
noncomputable def rhoV2 (M t : ℕ) : ℝ :=
  ((t : ℝ) * Real.logb 2 t) ^ (-(1 / ((M : ℝ) + 1)))

/-! ### Elementary facts -/

theorem one_le_logb_of_two_le {t : ℕ} (ht : 2 ≤ t) : 1 ≤ Real.logb 2 (t : ℝ) := by
  rw [Real.le_logb_iff_rpow_le one_lt_two (by positivity), Real.rpow_one]
  exact_mod_cast ht

theorem logb_two_exp_le_two : Real.logb 2 (Real.exp 1) ≤ 2 := by
  rw [Real.logb_le_iff_le_rpow one_lt_two (Real.exp_pos 1)]
  have := Real.exp_one_lt_d9
  norm_num
  linarith

theorem half_lt_log_two : (1 : ℝ) / 2 < Real.log 2 := by
  have := Real.log_two_gt_d9
  linarith

/-- `log₂ y ≤ 2y` for `y ≥ 1`. -/
theorem logb_le_two_mul {y : ℝ} (hy : 1 ≤ y) : Real.logb 2 y ≤ 2 * y := by
  have hl2 := half_lt_log_two
  have hlog : Real.log y ≤ y - 1 := Real.log_le_sub_one_of_pos (by linarith)
  have hlog0 : 0 ≤ Real.log y := Real.log_nonneg hy
  unfold Real.logb
  rw [div_le_iff₀ (by linarith)]
  nlinarith

/-- `log₂ y ≥ 0` for `y ≥ 1`. -/
theorem logb_nonneg_of_one_le {y : ℝ} (hy : 1 ≤ y) : 0 ≤ Real.logb 2 y :=
  Real.logb_nonneg one_lt_two hy

/-- `log₂ x ≤ 3√x` for `x ≥ 1`. -/
theorem logb_le_three_sqrt {x : ℝ} (hx : 1 ≤ x) : Real.logb 2 x ≤ 3 * Real.sqrt x := by
  have hl2 := half_lt_log_two
  have hs1 : 1 ≤ Real.sqrt x := Real.one_le_sqrt.mpr hx
  have hlog : Real.log (Real.sqrt x) ≤ Real.sqrt x - 1 :=
    Real.log_le_sub_one_of_pos (by linarith)
  have hls : Real.log (Real.sqrt x) = Real.log x / 2 := Real.log_sqrt (by linarith)
  have hlog0 : 0 ≤ Real.log x := Real.log_nonneg hx
  have hl23 : (2 : ℝ) / 3 < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  unfold Real.logb
  rw [div_le_iff₀ (by linarith)]
  nlinarith

/-- If `(A : ℝ) ≤ log₂ n` for a natural `A`, then `A ≤ n`. -/
theorem nat_le_of_le_logb {A n : ℕ} (h : (A : ℝ) ≤ Real.logb 2 n) : A ≤ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : (A : ℝ) ≤ 0 := by simpa using h
    have : A = 0 := by exact_mod_cast le_antisymm this (Nat.cast_nonneg A)
    omega
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : (2 : ℝ) ^ (A : ℝ) ≤ n := by
    rw [← Real.rpow_logb two_pos (by norm_num) hnr]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) h
  rw [Real.rpow_natCast] at h1
  have h2 : A < 2 ^ A := Nat.lt_two_pow_self
  have h3 : ((2 ^ A : ℕ) : ℝ) ≤ n := by push_cast; exact h1
  have : 2 ^ A ≤ n := by exact_mod_cast h3
  omega

/-- The admissibility condition `t log₂ t ≥ 2^{M+1}` is upward closed in `t ≥ 2`. -/
theorem admissible_mono (M : ℕ) {t t' : ℕ} (ht : 2 ≤ t) (htt : t ≤ t')
    (hadm : (2 : ℝ) ^ (M + 1) ≤ (t : ℝ) * Real.logb 2 t) :
    (2 : ℝ) ^ (M + 1) ≤ (t' : ℝ) * Real.logb 2 t' := by
  have h0 : (0 : ℝ) < t := by linarith [(show (2 : ℝ) ≤ t by exact_mod_cast ht)]
  have h1 : (t : ℝ) ≤ t' := by exact_mod_cast htt
  have hl1 := one_le_logb_of_two_le ht
  have hl : Real.logb 2 (t : ℝ) ≤ Real.logb 2 t' := Real.logb_le_logb_of_le one_lt_two h0 h1
  calc _ ≤ (t : ℝ) * Real.logb 2 t := hadm
    _ ≤ (t' : ℝ) * Real.logb 2 t' := by
        apply mul_le_mul h1 hl (by linarith) (by linarith)

/-! ### The parameters -/

section Params

variable {r f : ℕ}

theorem constKv2_ge (hr : 2 ≤ r) (hf : r ≤ f) :
    (4 : ℝ) ≤ (2 * f : ℝ) ^ f ∧ 128 * 2 ^ r ≤ constKv2 r f ∧ (2 * f : ℝ) ≤ constKv2 r f ∧
      ((r ^ 2 : ℕ) : ℝ) ≤ constKv2 r f ∧ 10 ≤ constKv2 r f := by
  have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hf2 : (2 : ℝ) ≤ f := by exact_mod_cast (hr.trans hf)
  have hf1 : 1 ≤ f := by omega
  have h2f : (4 : ℝ) ≤ 2 * f := by linarith
  have hpf : (2 * f : ℝ) ≤ (2 * f : ℝ) ^ f := by
    calc (2 * f : ℝ) = (2 * f : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ _ := pow_le_pow_right₀ (by linarith) hf1
  have h4 : (4 : ℝ) ≤ (2 * f : ℝ) ^ f := h2f.trans hpf
  have hp : (2 : ℝ) ^ (r + 5) = 32 * 2 ^ r := by rw [pow_add]; norm_num; ring
  have hrpow : (r : ℝ) ≤ 2 ^ r := by
    have : r < 2 ^ r := Nat.lt_two_pow_self
    exact_mod_cast this.le
  have h2r : (0 : ℝ) < 2 ^ r := by positivity
  unfold constKv2
  rw [hp]
  have hA : 64 * 2 ^ r ≤ (r : ℝ) * (32 * 2 ^ r) := by nlinarith
  have hB : 256 * 2 ^ r ≤ (r : ℝ) * (32 * 2 ^ r) * (2 * f : ℝ) ^ f := by nlinarith
  refine ⟨h4, ?_, ?_, ?_, ?_⟩
  · nlinarith
  · have : (1 : ℝ) ≤ r * (32 * 2 ^ r) := by nlinarith
    nlinarith
  · push_cast
    have : (r : ℝ) ^ 2 ≤ r * (32 * 2 ^ r) := by nlinarith
    nlinarith
  · have : (2 : ℝ) ≤ 2 ^ r := by
      calc (2 : ℝ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ r := pow_le_pow_right₀ (by norm_num) (by omega)
    linarith

end Params

/-! ### Corollary 2's inequality for the (D-v2) parameters -/

/-- The inequality (3.3) of Corollary 2 for `ρ = (t log₂ t)^{−1/(M+1)}`, `σ = ε(F,ρ)`, from
`log₂ n ≥ K·T(t)`. (Admissibility is not needed here: `ρ ≤ 1` suffices.) -/
theorem hyp_v2 (r f : ℕ) (hr : 2 ≤ r) (hf : r ≤ f) (t : ℕ) (ht : 2 ≤ t) (L : ℝ)
    (hL : constKv2 r f * boundTv2 r (f.choose r) t ≤ L) :
    (r : ℝ) * (2 * t : ℝ) ^ (r - 1) / sigF r f (rhoV2 (f.choose r) t)
      + (2 * t : ℝ) ^ r * hb (rhoV2 (f.choose r) t) ≤ 1 / 8 * t * L := by
  obtain ⟨hf4, hK128, -, -, -⟩ := constKv2_ge hr hf
  set M := f.choose r with hMdef
  set x : ℝ := (t : ℝ) with hxdef
  have hx2 : (2 : ℝ) ≤ x := by rw [hxdef]; exact_mod_cast ht
  have hx0 : 0 < x := by linarith
  set ℓ := Real.logb 2 x with hℓdef
  have hℓ1 : 1 ≤ ℓ := one_le_logb_of_two_le ht
  have hℓ0 : 0 < ℓ := by linarith
  set m : ℝ := (M : ℝ) + 1 with hmdef
  have hm1 : 1 ≤ m := by rw [hmdef]; linarith [(Nat.cast_nonneg M : (0 : ℝ) ≤ M)]
  have hm0 : 0 < m := by linarith
  have hMm : (M : ℝ) / m = 1 - 1 / m := by
    rw [hmdef]; field_simp; ring
  set u := x * ℓ with hudef
  have hu0 : 0 < u := mul_pos hx0 hℓ0
  have hu1 : 1 ≤ u := by rw [hudef]; nlinarith
  set ρ := rhoV2 M t with hρdef
  have hρ : ρ = u ^ (-(1 / m)) := rfl
  have hρ0 : 0 < ρ := by rw [hρ]; exact Real.rpow_pos_of_pos hu0 _
  have hρ1 : ρ ≤ 1 := by
    rw [hρ]
    exact Real.rpow_le_one_of_one_le_of_nonpos hu1 (by
      have : 0 < 1 / m := by positivity
      linarith)
  set T := boundTv2 r M t with hTdef
  have hT : T = x ^ ((r : ℝ) - 1 - 1 / m) * ℓ ^ ((M : ℝ) / m) := rfl
  have hT0 : 0 ≤ T := by
    rw [hT]; exact mul_nonneg (Real.rpow_nonneg hx0.le _) (Real.rpow_nonneg hℓ0.le _)
  set K := constKv2 r f with hKdef
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 2 := ⟨r - 2, by omega⟩
  have e1 : k + 2 - 1 = k + 1 := by omega
  rw [e1]
  -- the simplex term
  have hsig : 1 / sigF (k + 2) f ρ = 4 * (2 * f : ℝ) ^ f * u ^ ((M : ℝ) / m) := by
    unfold sigF
    rw [← hMdef, hρ, ← Real.rpow_natCast, ← Real.rpow_mul hu0.le]
    have h1 : -(1 / m) * (M : ℝ) = -((M : ℝ) / m) := by ring
    rw [h1, Real.rpow_neg hu0.le]
    have : (0 : ℝ) < u ^ ((M : ℝ) / m) := Real.rpow_pos_of_pos hu0 _
    have : (0 : ℝ) < (2 * f : ℝ) ^ f := by linarith
    field_simp
  have hTsimp : x ^ k * u ^ ((M : ℝ) / m) = T := by
    rw [hT, hudef, Real.mul_rpow hx0.le hℓ0.le, ← mul_assoc, ← Real.rpow_natCast,
      ← Real.rpow_add hx0]
    congr 2
    rw [hMm]; push_cast; ring
  have c1 : ((k + 2 : ℕ) : ℝ) * 2 ^ (k + 1) * x ^ k * (1 / sigF (k + 2) f ρ) ≤ L / 16 := by
    rw [hsig]
    calc ((k + 2 : ℕ) : ℝ) * 2 ^ (k + 1) * x ^ k * (4 * (2 * f : ℝ) ^ f * u ^ ((M : ℝ) / m))
        = K * (x ^ k * u ^ ((M : ℝ) / m)) / 16 := by
          rw [hKdef, constKv2]; ring
      _ = K * T / 16 := by rw [hTsimp]
      _ ≤ L / 16 := by gcongr
  -- the defect term
  have hlogu : Real.logb 2 u = ℓ + Real.logb 2 ℓ := by
    rw [hudef, Real.logb_mul hx0.ne' hℓ0.ne']
  have hlog : Real.logb 2 (Real.exp 1 / ρ) =
      Real.logb 2 (Real.exp 1) + 1 / m * (ℓ + Real.logb 2 ℓ) := by
    rw [Real.logb_div (Real.exp_pos 1).ne' hρ0.ne', hρ, Real.logb_rpow_eq_mul_logb_of_pos hu0,
      hlogu]
    ring
  have hB : Real.logb 2 (Real.exp 1) + 1 / m * (ℓ + Real.logb 2 ℓ) ≤ 5 * ℓ := by
    have h1 := logb_two_exp_le_two
    have h2 := logb_le_two_mul hℓ1
    have h3 := logb_nonneg_of_one_le hℓ1
    have h4 : 1 / m ≤ 1 := by rw [div_le_one hm0]; exact hm1
    have h5 : 0 < 1 / m := by positivity
    have h6 : 1 / m * (ℓ + Real.logb 2 ℓ) ≤ ℓ + Real.logb 2 ℓ := by
      have : 0 ≤ ℓ + Real.logb 2 ℓ := by linarith
      nlinarith
    linarith
  have hhb := hb_le' ρ hρ0 hρ1
  rw [hlog] at hhb
  have hhb5 : hb ρ ≤ ρ * (5 * ℓ) := hhb.trans (mul_le_mul_of_nonneg_left hB hρ0.le)
  have hTdef2 : x ^ (k + 1) * ρ * ℓ = T := by
    rw [hT, hρ, hudef, Real.mul_rpow hx0.le hℓ0.le]
    have hx' : x ^ (k + 1) * (x ^ (-(1 / m)) * ℓ ^ (-(1 / m))) * ℓ
        = (x ^ ((k + 1 : ℕ) : ℝ) * x ^ (-(1 / m))) * (ℓ ^ (-(1 / m)) * ℓ) := by
      rw [Real.rpow_natCast]; ring
    rw [hx', ← Real.rpow_add hx0, ← Real.rpow_add_one hℓ0.ne']
    congr 2
    · push_cast; ring
    · rw [hMm]; ring
  have c2 : 2 ^ (k + 2) * x ^ (k + 1) * hb ρ ≤ L / 16 := by
    have hK80 : 80 * 2 ^ (k + 2) * T ≤ K * T := by
      apply mul_le_mul_of_nonneg_right _ hT0
      have : (0 : ℝ) < 2 ^ (k + 2) := by positivity
      linarith
    calc 2 ^ (k + 2) * x ^ (k + 1) * hb ρ ≤ 2 ^ (k + 2) * x ^ (k + 1) * (ρ * (5 * ℓ)) := by
          gcongr
      _ = 5 * 2 ^ (k + 2) * (x ^ (k + 1) * ρ * ℓ) := by ring
      _ = 5 * 2 ^ (k + 2) * T := by rw [hTdef2]
      _ ≤ L / 16 := by linarith
  calc ((k + 2 : ℕ) : ℝ) * (2 * x) ^ (k + 1) / sigF (k + 2) f ρ + (2 * x) ^ (k + 2) * hb ρ
      = x * (((k + 2 : ℕ) : ℝ) * 2 ^ (k + 1) * x ^ k * (1 / sigF (k + 2) f ρ))
        + x * (2 ^ (k + 2) * x ^ (k + 1) * hb ρ) := by ring
    _ ≤ x * (L / 16) + x * (L / 16) := by gcongr
    _ = 1 / 8 * x * L := by ring

/-! ### Side conditions -/

/-- `T(t) ≥ √t` (so in particular `T(t) ≥ 1`). -/
theorem boundTv2_ge_sqrt (r M t : ℕ) (hr : 2 ≤ r) (hM : 1 ≤ M) (ht : 2 ≤ t) :
    Real.sqrt t ≤ boundTv2 r M t := by
  have hx1 : (1 : ℝ) ≤ t := by exact_mod_cast (show 1 ≤ t by omega)
  have hℓ1 := one_le_logb_of_two_le ht
  have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hm : (1 : ℝ) / ((M : ℝ) + 1) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have hexp : (1 : ℝ) / 2 ≤ (r : ℝ) - 1 - 1 / ((M : ℝ) + 1) := by linarith
  unfold boundTv2
  rw [Real.sqrt_eq_rpow]
  calc (t : ℝ) ^ ((1 : ℝ) / 2) ≤ (t : ℝ) ^ ((r : ℝ) - 1 - 1 / ((M : ℝ) + 1)) :=
        Real.rpow_le_rpow_of_exponent_le hx1 hexp
    _ = (t : ℝ) ^ ((r : ℝ) - 1 - 1 / ((M : ℝ) + 1)) * 1 := (mul_one _).symm
    _ ≤ _ := by
        gcongr
        exact Real.one_le_rpow hℓ1 (by positivity)

/-- `ρ ≤ 1/2` is exactly the admissibility condition (one direction used here). -/
theorem rhoV2_le_half (M t : ℕ) (ht : 2 ≤ t)
    (hadm : (2 : ℝ) ^ (M + 1) ≤ (t : ℝ) * Real.logb 2 t) : rhoV2 M t ≤ 1 / 2 := by
  have hℓ1 := one_le_logb_of_two_le ht
  have hx0 : (0 : ℝ) < t := by exact_mod_cast (show 0 < t by omega)
  set u := (t : ℝ) * Real.logb 2 t with hu
  have hu0 : 0 < u := mul_pos hx0 (by linarith)
  have hm0 : (0 : ℝ) < (M : ℝ) + 1 := by positivity
  unfold rhoV2
  rw [← hu, Real.rpow_neg hu0.le]
  have h2 : (2 : ℝ) ≤ u ^ (1 / ((M : ℝ) + 1)) := by
    have h := Real.rpow_le_rpow (by positivity) hadm (le_of_lt (one_div_pos.mpr hm0))
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at h
    push_cast at h
    rwa [mul_one_div_cancel hm0.ne', Real.rpow_one] at h
  rw [inv_le_comm₀ (by linarith) (by norm_num)]
  linarith

/-! ### Theorem D, part (D-v2) -/

/-- **Theorem D, part (D-v2), main part**, from Corollary 2 and Lemma 6.1. -/
theorem theoremDv2_of (h2 : Cor2Stmt) (h6 : Lemma61Stmt) (r f : ℕ) (hr : 2 ≤ r) (hf : r ≤ f)
    (F : Finset (Finset (Fin f))) (hF : IsUniform r F) (t : ℕ) (ht : 2 ≤ t)
    (hadm : (2 : ℝ) ^ (f.choose r + 1) ≤ (t : ℝ) * Real.logb 2 t) (n : ℕ)
    (hn : constKv2 r f * boundTv2 r (f.choose r) t ≤ Real.logb 2 n)
    (H : Finset (Finset (Fin n))) (hH : IsUniform r H) (hHF : ¬ HasInducedCopy r F H) :
    ContainsK r t H ∨ ContainsK r t (compl r H) := by
  obtain ⟨-, -, hK2f, hKr2, hK10⟩ := constKv2_ge hr hf
  set L := Real.logb 2 (n : ℝ) with hLdef
  set T := boundTv2 r (f.choose r) t with hTdef
  set K := constKv2 r f with hKdef
  have hsq := boundTv2_ge_sqrt r (f.choose r) t hr (Nat.choose_pos hf) ht
  have hx1 : (1 : ℝ) ≤ t := by exact_mod_cast (show 1 ≤ t by omega)
  have hs1 : 1 ≤ Real.sqrt t := Real.one_le_sqrt.mpr hx1
  have hT1 : 1 ≤ T := hs1.trans hsq
  have hK0 : 0 ≤ K := by linarith
  have hKL : K ≤ L := by nlinarith
  have hn2f : 2 * f ≤ n := nat_le_of_le_logb (by push_cast; linarith)
  have hnr : r ^ 2 ≤ n := nat_le_of_le_logb (by linarith)
  -- `log₂ n ≥ 4 + 2 log₂ t`
  have hℓ3 := logb_le_three_sqrt hx1
  have hL4 : 4 + 2 * Real.logb 2 t ≤ L := by
    have : 10 * Real.sqrt t ≤ K * T := by
      calc 10 * Real.sqrt t ≤ K * Real.sqrt t := by gcongr
        _ ≤ K * T := by gcongr
    linarith
  have hnpos : (0 : ℝ) < n := by
    have : 1 ≤ n := by have := Nat.one_le_two_pow (n := r); nlinarith
    exact_mod_cast this
  have hx0 : (0 : ℝ) < t := by linarith
  have htn : (t : ℝ) ≤ Real.sqrt n / Real.exp 1 := by
    have hsqrt : Real.sqrt n = (2 : ℝ) ^ (L / 2) := by
      rw [Real.sqrt_eq_rpow]
      conv_lhs => rw [← Real.rpow_logb two_pos (by norm_num) hnpos]
      rw [← Real.rpow_mul (by norm_num), ← hLdef]
      ring_nf
    have h4t : (2 : ℝ) ^ (2 + Real.logb 2 t) = 4 * t := by
      rw [Real.rpow_add two_pos, Real.rpow_logb two_pos (by norm_num) hx0]; norm_num
    have hle : (2 : ℝ) ^ (2 + Real.logb 2 t) ≤ 2 ^ (L / 2) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    rw [hsqrt, le_div_iff₀ (Real.exp_pos 1)]
    have := Real.exp_one_lt_d9
    nlinarith
  exact core h2 h6 r f hr hf F hF n H hH hHF (rhoV2 (f.choose r) t) t
    (Real.rpow_pos_of_pos (mul_pos hx0 (by have := one_le_logb_of_two_le ht; linarith)) _)
    (rhoV2_le_half _ t ht hadm) hn2f hnr ht htn (hyp_v2 r f hr hf t ht L hn)

/-- **Theorem D, part (D-v2): the explicit log bound over Ramsey witnesses**, from Corollary 2 and
Lemma 6.1. -/
theorem theoremDv2_ramsey_of (h2 : Cor2Stmt) (h6 : Lemma61Stmt) (r f : ℕ) (hr : 2 ≤ r)
    (hf : r ≤ f) (F : Finset (Finset (Fin f))) (hF : IsUniform r F) (t : ℕ) (ht : 2 ≤ t)
    (hadm : (2 : ℝ) ^ (f.choose r + 1) ≤ (t : ℝ) * Real.logb 2 t) (n : ℕ)
    (hw : RamseyWitness r F t n) :
    Real.logb 2 n < constKv2 r f * boundTv2 r (f.choose r) t := by
  obtain ⟨H, hH, hHF, hK1, hK2⟩ := hw
  by_contra hle
  push Not at hle
  rcases theoremDv2_of h2 h6 r f hr hf F hF t ht hadm n hle H hH hHF with h | h
  · exact hK1 h
  · exact hK2 h

theorem constKv2_mul_boundTv2_pos (r f t : ℕ) (hr : 2 ≤ r) (hf : r ≤ f) (ht : 2 ≤ t) :
    0 < constKv2 r f * boundTv2 r (f.choose r) t := by
  obtain ⟨-, -, -, -, hK10⟩ := constKv2_ge hr hf
  have hsq := boundTv2_ge_sqrt r (f.choose r) t hr (Nat.choose_pos hf) ht
  have hx1 : (1 : ℝ) ≤ t := by exact_mod_cast (show 1 ≤ t by omega)
  have hs1 : 1 ≤ Real.sqrt t := Real.one_le_sqrt.mpr hx1
  have : 0 < boundTv2 r (f.choose r) t := by linarith
  positivity

/-- **Theorem D, part (D-v2), via `ramseyR`**, from Corollary 2 and Lemma 6.1. -/
theorem theoremDv2_ramseyR_of (h2 : Cor2Stmt) (h6 : Lemma61Stmt) (r f : ℕ) (hr : 2 ≤ r)
    (hf : r ≤ f) (F : Finset (Finset (Fin f))) (hF : IsUniform r F) (t : ℕ) (ht : 2 ≤ t)
    (hadm : (2 : ℝ) ^ (f.choose r + 1) ≤ (t : ℝ) * Real.logb 2 t) :
    BddAbove {n | RamseyWitness r F t n} ∧
      Real.logb 2 (ramseyR r F t) < constKv2 r f * boundTv2 r (f.choose r) t := by
  have h := theoremDv2_ramsey_of h2 h6 r f hr hf F hF t ht hadm
  have hbdd : BddAbove {n | RamseyWitness r F t n} :=
    bdd_of_logb_le fun n hn => (h n hn).le
  exact ⟨hbdd, logb_sSup_lt (constKv2_mul_boundTv2_pos r f t hr hf ht) hbdd h⟩

/-! ### Corollary D′: every `c < 1/(M+1)` -/

/-- Tangent-line bound: `log₂ y ≤ ε y + log₂(1/(e ε ln 2))` for `y > 0`, `ε > 0`. -/
theorem logb_le_tangent {y ε : ℝ} (hy : 0 < y) (hε : 0 < ε) :
    Real.logb 2 y ≤ ε * y + Real.logb 2 (1 / (Real.exp 1 * ε * Real.log 2)) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set a := 1 / (ε * Real.log 2) with ha
  have ha0 : 0 < a := by positivity
  have h1 : Real.log (y / a) ≤ y / a - 1 := Real.log_le_sub_one_of_pos (by positivity)
  rw [Real.log_div hy.ne' ha0.ne'] at h1
  have hya : y / a = ε * Real.log 2 * y := by rw [ha]; field_simp
  have hae : 1 / (Real.exp 1 * ε * Real.log 2) = a / Real.exp 1 := by
    rw [ha]; field_simp
  rw [hae]
  unfold Real.logb
  rw [Real.log_div ha0.ne' (Real.exp_pos 1).ne', Real.log_exp]
  rw [div_le_iff₀ hl2, add_mul, div_mul_cancel₀ _ hl2.ne']
  rw [hya] at h1
  nlinarith

/-- `K·T(t) ≤ t^{r−1−c}` once `log₂ t ≥ x₀(F,c)`. -/
theorem KT_le_rpow (r f : ℕ) (hr : 2 ≤ r) (hf : r ≤ f) (c : ℝ)
    (hc : c < 1 / ((f.choose r : ℝ) + 1)) (t : ℕ) (ht : 2 ≤ t)
    (hx : (2 : ℝ) ^ thrXv2 r f c ≤ t) :
    constKv2 r f * boundTv2 r (f.choose r) t ≤ (t : ℝ) ^ ((r : ℝ) - 1 - c) := by
  obtain ⟨-, -, -, -, hK10⟩ := constKv2_ge hr hf
  have hM1 : 1 ≤ f.choose r := Nat.choose_pos hf
  set M := f.choose r with hMdef
  set x : ℝ := (t : ℝ) with hxdef
  have hx2 : (2 : ℝ) ≤ x := by rw [hxdef]; exact_mod_cast ht
  have hx0 : 0 < x := by linarith
  set ℓ := Real.logb 2 x with hℓdef
  have hℓ1 : 1 ≤ ℓ := one_le_logb_of_two_le ht
  have hℓ0 : 0 < ℓ := by linarith
  set m : ℝ := (M : ℝ) + 1 with hmdef
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hM1
  have hm0 : 0 < m := by linarith
  set δ := 1 / m - c with hδdef
  have hδ : 0 < δ := by linarith
  set K := constKv2 r f with hKdef
  have hK0 : 0 < K := by linarith
  set C' := Real.logb 2 (2 * (M : ℝ) / (Real.exp 1 * δ * m * Real.log 2)) with hC'
  have hx0def : thrXv2 r f c = 2 / δ * (Real.logb 2 K + (M : ℝ) / m * max 0 C') := rfl
  -- ℓ ≥ x₀
  have hℓx : thrXv2 r f c ≤ ℓ := by
    have := Real.logb_le_logb_of_le one_lt_two (by positivity) hx
    rwa [Real.logb_rpow two_pos (by norm_num)] at this
  rw [hx0def] at hℓx
  -- tangent bound with ε = δ m / (2M)
  set ε := δ * m / (2 * M) with hεdef
  have hε : 0 < ε := by positivity
  have htan := logb_le_tangent hℓ0 hε
  have hCε : 1 / (Real.exp 1 * ε * Real.log 2) = 2 * (M : ℝ) / (Real.exp 1 * δ * m * Real.log 2) := by
    rw [hεdef]; field_simp
  rw [hCε, ← hC'] at htan
  have hMm0 : 0 ≤ (M : ℝ) / m := by positivity
  have hMε : (M : ℝ) / m * ε = δ / 2 := by rw [hεdef]; field_simp
  -- log₂ K + (M/m) log₂ ℓ ≤ δ ℓ
  have hlog : Real.logb 2 K + (M : ℝ) / m * Real.logb 2 ℓ ≤ δ * ℓ := by
    have h1 : (M : ℝ) / m * Real.logb 2 ℓ ≤ (M : ℝ) / m * (ε * ℓ + C') :=
      mul_le_mul_of_nonneg_left htan hMm0
    have h2 : (M : ℝ) / m * C' ≤ (M : ℝ) / m * max 0 C' :=
      mul_le_mul_of_nonneg_left (le_max_right _ _) hMm0
    have h3 : 2 / δ * (Real.logb 2 K + (M : ℝ) / m * max 0 C') * δ =
        2 * (Real.logb 2 K + (M : ℝ) / m * max 0 C') := by field_simp
    have h4 := mul_le_mul_of_nonneg_right hℓx hδ.le
    rw [h3] at h4
    nlinarith
  -- exponentiate
  have hlhs : 0 < K * ℓ ^ ((M : ℝ) / m) := by positivity
  have hkey : K * ℓ ^ ((M : ℝ) / m) ≤ x ^ δ := by
    rw [← Real.logb_le_logb one_lt_two hlhs (by positivity), Real.logb_mul hK0.ne'
      (by positivity), Real.logb_rpow_eq_mul_logb_of_pos hℓ0,
      Real.logb_rpow_eq_mul_logb_of_pos hx0]
    linarith
  show K * (x ^ ((r : ℝ) - 1 - 1 / m) * ℓ ^ ((M : ℝ) / m)) ≤ x ^ ((r : ℝ) - 1 - c)
  have hsplit : x ^ ((r : ℝ) - 1 - c) = x ^ ((r : ℝ) - 1 - 1 / m) * x ^ δ := by
    rw [← Real.rpow_add hx0, hδdef]; ring_nf
  rw [hsplit]
  calc K * (x ^ ((r : ℝ) - 1 - 1 / m) * ℓ ^ ((M : ℝ) / m))
      = x ^ ((r : ℝ) - 1 - 1 / m) * (K * ℓ ^ ((M : ℝ) / m)) := by ring
    _ ≤ x ^ ((r : ℝ) - 1 - 1 / m) * x ^ δ := by gcongr

/-- **Corollary D′, explicit form**, from Corollary 2 and Lemma 6.1. -/
theorem theoremDv2_power_of (h2 : Cor2Stmt) (h6 : Lemma61Stmt) (r f : ℕ) (hr : 2 ≤ r)
    (hf : r ≤ f) (F : Finset (Finset (Fin f))) (hF : IsUniform r F) (c : ℝ)
    (hc : c < 1 / ((f.choose r : ℝ) + 1)) (t : ℕ) (ht : 2 ≤ t)
    (hadm : (2 : ℝ) ^ (f.choose r + 1) ≤ (t : ℝ) * Real.logb 2 t)
    (hx : (2 : ℝ) ^ thrXv2 r f c ≤ t) (n : ℕ) (hw : RamseyWitness r F t n) :
    Real.logb 2 n < (t : ℝ) ^ ((r : ℝ) - 1 - c) :=
  (theoremDv2_ramsey_of h2 h6 r f hr hf F hF t ht hadm n hw).trans_le
    (KT_le_rpow r f hr hf c hc t ht hx)

/-- The single integer threshold `max(⌈2^{x₀}⌉, 2^{M+1})` implies both conditions. -/
theorem conds_of_nat_threshold (r f : ℕ) (c : ℝ) (t : ℕ)
    (ht : max ⌈(2 : ℝ) ^ thrXv2 r f c⌉₊ (2 ^ (f.choose r + 1)) ≤ t) :
    2 ≤ t ∧ (2 : ℝ) ^ (f.choose r + 1) ≤ (t : ℝ) * Real.logb 2 t ∧
      (2 : ℝ) ^ thrXv2 r f c ≤ t := by
  have h1 : ⌈(2 : ℝ) ^ thrXv2 r f c⌉₊ ≤ t := le_of_max_le_left ht
  have h2 : 2 ^ (f.choose r + 1) ≤ t := le_of_max_le_right ht
  have h4 : 2 ≤ 2 ^ (f.choose r + 1) := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (f.choose r + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have ht2 : 2 ≤ t := h4.trans h2
  refine ⟨ht2, ?_, ?_⟩
  · have hℓ1 := one_le_logb_of_two_le ht2
    have h2' : (2 : ℝ) ^ (f.choose r + 1) ≤ t := by exact_mod_cast h2
    have : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    nlinarith
  · exact (Nat.le_ceil _).trans (by exact_mod_cast h1)

theorem theoremDv2_power_nat_of (h2 : Cor2Stmt) (h6 : Lemma61Stmt) (r f : ℕ) (hr : 2 ≤ r)
    (hf : r ≤ f) (F : Finset (Finset (Fin f))) (hF : IsUniform r F) (c : ℝ)
    (hc : c < 1 / ((f.choose r : ℝ) + 1)) (t : ℕ)
    (ht : max ⌈(2 : ℝ) ^ thrXv2 r f c⌉₊ (2 ^ (f.choose r + 1)) ≤ t) (n : ℕ)
    (hw : RamseyWitness r F t n) :
    Real.logb 2 n < (t : ℝ) ^ ((r : ℝ) - 1 - c) := by
  obtain ⟨ht2, hadm, hx⟩ := conds_of_nat_threshold r f c t ht
  exact theoremDv2_power_of h2 h6 r f hr hf F hF c hc t ht2 hadm hx n hw

theorem theoremDv2_power_ramseyR_of (h2 : Cor2Stmt) (h6 : Lemma61Stmt) (r f : ℕ) (hr : 2 ≤ r)
    (hf : r ≤ f) (F : Finset (Finset (Fin f))) (hF : IsUniform r F) (c : ℝ)
    (hc : c < 1 / ((f.choose r : ℝ) + 1)) :
    ∃ t₀ : ℕ, ∀ t, t₀ ≤ t → BddAbove {n | RamseyWitness r F t n} ∧
      Real.logb 2 (ramseyR r F t) < (t : ℝ) ^ ((r : ℝ) - 1 - c) := by
  refine ⟨max ⌈(2 : ℝ) ^ thrXv2 r f c⌉₊ (2 ^ (f.choose r + 1)), fun t ht => ?_⟩
  have h := theoremDv2_power_nat_of h2 h6 r f hr hf F hF c hc t ht
  obtain ⟨ht2, -, -⟩ := conds_of_nat_threshold r f c t ht
  have hbdd : BddAbove {n | RamseyWitness r F t n} :=
    bdd_of_logb_le fun n hn => (h n hn).le
  have hpos : (0 : ℝ) < (t : ℝ) ^ ((r : ℝ) - 1 - c) := by
    have : (0 : ℝ) < t := by exact_mod_cast (show 0 < t by omega)
    exact Real.rpow_pos_of_pos this _
  exact ⟨hbdd, logb_sSup_lt hpos hbdd h⟩

end P1
