import P1Lean.Entropy.Core

/-!
# Binary entropy in bits, and entropy of Boolean variables

* `binEnt2 x = h(x) = -x log₂ x - (1-x) log₂ (1-x)` (`= Real.binEntropy x / log 2`).
* `entOn_bool` / `condEntOn_bool` **(E5)**.
* `binEnt2_le_mul_logb` **(1.1)**: `h(η) ≤ η log₂ (e / η)` for `0 < η ≤ 1`.
* monotonicity on `[0, 1/2]`, concavity, Jensen, `h ≤ 1`, `h(1/2) = 1`, chord bound `2x ≤ h(x)`.
* `entOn_eq_sum_univ`, `entOn_mul_log_two` (conversion to nats), `entOn_of_uniform`.
-/

open Finset Real

set_option linter.unusedSectionVars false

namespace P1Entropy

/-! ### Binary entropy in bits -/

/-- Binary entropy in bits. -/
noncomputable def binEnt2 (x : ℝ) : ℝ := binEntropy x / log 2

lemma binEnt2_eq (x : ℝ) : binEnt2 x = -x * logb 2 x - (1 - x) * logb 2 (1 - x) := by
  rw [binEnt2, binEntropy, logb, logb, log_inv, log_inv]
  ring

lemma binEnt2_eq' (x : ℝ) :
    binEnt2 x = x * logb 2 (1 / x) + (1 - x) * logb 2 (1 / (1 - x)) := by
  rw [binEnt2_eq, one_div, one_div, logb_inv, logb_inv]
  ring

@[simp] lemma binEnt2_zero : binEnt2 0 = 0 := by simp [binEnt2]
@[simp] lemma binEnt2_one : binEnt2 1 = 0 := by simp [binEnt2]
@[simp] lemma binEnt2_one_sub (x : ℝ) : binEnt2 (1 - x) = binEnt2 x := by simp [binEnt2]

lemma binEnt2_half : binEnt2 (1 / 2) = 1 := by
  rw [binEnt2, one_div, binEntropy_two_inv, div_self (log_pos one_lt_two).ne']

lemma binEnt2_nonneg {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : 0 ≤ binEnt2 x :=
  div_nonneg (binEntropy_nonneg h0 h1) (log_pos one_lt_two).le

lemma binEnt2_le_one (x : ℝ) : binEnt2 x ≤ 1 := by
  rw [binEnt2, div_le_one (log_pos one_lt_two)]
  exact binEntropy_le_log_two

lemma binEnt2_strictMonoOn : StrictMonoOn binEnt2 (Set.Icc 0 (1 / 2)) := by
  intro x hx y hy hxy
  rw [one_div] at hx hy
  exact div_lt_div_of_pos_right (binEntropy_strictMonoOn hx hy hxy) (log_pos one_lt_two)

lemma binEnt2_monotoneOn : MonotoneOn binEnt2 (Set.Icc 0 (1 / 2)) :=
  binEnt2_strictMonoOn.monotoneOn

lemma binEnt2_strictAntiOn : StrictAntiOn binEnt2 (Set.Icc (1 / 2) 1) := by
  intro x hx y hy hxy
  rw [one_div] at hx hy
  exact div_lt_div_of_pos_right (binEntropy_strictAntiOn hx hy hxy) (log_pos one_lt_two)

lemma concaveOn_binEnt2 : ConcaveOn ℝ (Set.Icc 0 1) binEnt2 := by
  have := strictConcave_binEntropy.concaveOn.smul (inv_nonneg.2 (log_pos one_lt_two).le)
  convert this using 2 with x
  rw [binEnt2, smul_eq_mul, div_eq_inv_mul]

/-- Jensen for the binary entropy: `∑ w_c h(x_c) ≤ h(∑ w_c x_c)`. -/
lemma binEnt2_jensen {κ : Type*} (t : Finset κ) (w x : κ → ℝ) (hw : ∀ i ∈ t, 0 ≤ w i)
    (hw1 : ∑ i ∈ t, w i = 1) (hx : ∀ i ∈ t, x i ∈ Set.Icc (0 : ℝ) 1) :
    ∑ i ∈ t, w i * binEnt2 (x i) ≤ binEnt2 (∑ i ∈ t, w i * x i) :=
  concaveOn_binEnt2.le_map_sum hw hw1 hx

/-- Chord bound `2x ≤ h(x)` on `[0, 1/2]`. -/
lemma two_mul_le_binEnt2 {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1 / 2) : 2 * x ≤ binEnt2 x := by
  have := concaveOn_binEnt2.2 (show (0 : ℝ) ∈ Set.Icc 0 1 by norm_num)
    (show (1 / 2 : ℝ) ∈ Set.Icc 0 1 by norm_num) (show 0 ≤ 1 - 2 * x by linarith)
    (show 0 ≤ 2 * x by linarith) (by ring)
  simp only [smul_eq_mul, binEnt2_zero, binEnt2_half, mul_zero, zero_add, mul_one] at this
  convert this using 2
  ring

/-- **(1.1)** `h(η) ≤ η log₂ (e / η)` for `0 < η ≤ 1`. -/
theorem binEnt2_le_mul_logb {η : ℝ} (h0 : 0 < η) (h1 : η ≤ 1) :
    binEnt2 η ≤ η * logb 2 (exp 1 / η) := by
  have hl : 0 < log 2 := log_pos one_lt_two
  -- nats version: binEntropy η ≤ η * (1 - log η)
  have key : -(1 - η) * log (1 - η) ≤ η := by
    rcases h1.lt_or_eq with h1 | rfl
    · have hp : 0 < 1 - η := by linarith
      have := log_le_sub_one_of_pos (inv_pos.2 hp)
      rw [log_inv] at this
      have h2 : (1 - η)⁻¹ - 1 = η / (1 - η) := by field_simp; ring
      rw [h2] at this
      have := mul_le_mul_of_nonneg_left this hp.le
      rw [mul_div_cancel₀ _ hp.ne'] at this
      linarith
    · simp
  rw [binEnt2_eq, logb, logb, logb, log_div (exp_pos 1).ne' h0.ne', log_exp]
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
  have hi : 0 < (log 2)⁻¹ := inv_pos.2 hl
  nlinarith [mul_le_mul_of_nonneg_right key hi.le]

/-! ### Entropy as a sum over all values; conversion to nats -/

variable {Ω β γ : Type*} [DecidableEq β] [DecidableEq γ]

lemma probOn_eq_zero_of_not_mem {s : Finset Ω} {f : Ω → β} {b : β} (hb : b ∉ s.image f) :
    probOn s f b = 0 := by
  rw [probOn, div_eq_zero_iff]; left
  norm_cast
  rw [card_eq_zero, filter_eq_empty_iff]
  intro x hx hfx
  exact hb (mem_image.2 ⟨x, hx, hfx⟩)

lemma entOn_eq_sum_univ [Fintype β] (s : Finset Ω) (f : Ω → β) :
    entOn s f = ∑ b, probOn s f b * logb 2 (1 / probOn s f b) := by
  rw [entOn]
  refine sum_subset (subset_univ _) fun b _ hb => ?_
  simp [probOn_eq_zero_of_not_mem hb]

lemma sum_probOn_univ [Fintype β] (s : Finset Ω) (hs : s.Nonempty) (f : Ω → β) :
    ∑ b, probOn s f b = 1 := by
  rw [← sum_probOn s hs f]
  exact (sum_subset (subset_univ _) fun b _ hb => probOn_eq_zero_of_not_mem hb).symm

/-- Conversion to nats: `H(f) · ln 2 = ∑ negMulLog (p_b)`. -/
lemma entOn_mul_log_two (s : Finset Ω) (f : Ω → β) :
    entOn s f * log 2 = ∑ b ∈ s.image f, negMulLog (probOn s f b) := by
  rw [entOn, sum_mul]
  refine sum_congr rfl fun b _ => ?_
  rw [negMulLog, logb, one_div, log_inv, mul_assoc, div_mul_cancel₀ _ (log_pos one_lt_two).ne']
  ring

/-- Entropy of a uniformly distributed variable is the log of its support size. -/
theorem entOn_of_uniform (s : Finset Ω) (f : Ω → β)
    (h : ∀ b ∈ s.image f, ∀ b' ∈ s.image f, probOn s f b = probOn s f b') :
    entOn s f = logb 2 (#(s.image f)) := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp [entOn]
  obtain ⟨ω, hω⟩ := hs
  have hb0 : f ω ∈ s.image f := mem_image_of_mem f hω
  have hsum := sum_probOn s ⟨ω, hω⟩ f
  rw [sum_congr rfl (fun b hb => h b hb (f ω) hb0), sum_const, nsmul_eq_mul] at hsum
  have hp : probOn s f (f ω) = 1 / #(s.image f) := by
    have : (0 : ℝ) < #(s.image f) := by exact_mod_cast card_pos.2 ⟨_, hb0⟩
    field_simp; linarith
  rw [entOn, sum_congr rfl (fun b hb => by rw [h b hb (f ω) hb0]), sum_const, nsmul_eq_mul,
    hp, one_div_one_div, ← mul_assoc, mul_one_div_cancel (by exact_mod_cast
      (card_pos.2 ⟨_, hb0⟩).ne'), one_mul]

/-- Injective variables are uniform on `s`: `H(f) = log₂ |s|`. -/
theorem entOn_of_injOn {s : Finset Ω} {f : Ω → β} (hf : Set.InjOn f s) :
    entOn s f = logb 2 #s := by
  rw [entOn_of_uniform s f, card_image_of_injOn hf]
  intro b hb b' hb'
  obtain ⟨x, hx, rfl⟩ := mem_image.1 hb
  obtain ⟨y, hy, rfl⟩ := mem_image.1 hb'
  have e : ∀ z ∈ s, (#{a ∈ s | f a = f z}) = 1 := by
    intro z hz
    rw [card_eq_one]
    exact ⟨z, by ext a; simp only [mem_filter, mem_singleton]
                 exact ⟨fun h => hf h.1 hz h.2, fun h => by subst h; exact ⟨hz, rfl⟩⟩⟩
  simp only [probOn, e x hx, e y hy]

/-- Invariance of entropy under post-composition with a map injective on the range. -/
theorem entOn_comp_of_injOn (s : Finset Ω) (f : Ω → β) {φ : β → γ}
    (hφ : Set.InjOn φ (f '' s)) : entOn s (φ ∘ f) = entOn s f :=
  entOn_congr fun x hx y hy =>
    ⟨fun h => hφ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ h, fun h => by simp [h]⟩

/-! ### Boolean variables **(E5)** -/

lemma entOn_bool (s : Finset Ω) (f : Ω → Bool) : entOn s f = binEnt2 (probOn s f true) := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp [entOn, probOn]
  have h1 := sum_probOn_univ s hs f
  rw [Fintype.sum_bool] at h1
  rw [entOn_eq_sum_univ, Fintype.sum_bool, binEnt2_eq', show probOn s f false =
    1 - probOn s f true by linarith]

/-- **(E5)** For Boolean `f`, `H(f | g) = ∑_c Pr[g = c] · h(Pr[f = 1 | g = c])`. -/
theorem condEntOn_bool (s : Finset Ω) (f : Ω → Bool) (g : Ω → γ) :
    condEntOn s f g =
      ∑ c ∈ s.image g, probOn s g c * binEnt2 (probOn {x ∈ s | g x = c} f true) := by
  rw [condEntOn]
  simp only [entOn_bool]

theorem condEntOn_eq_sum_univ [Fintype γ] (s : Finset Ω) (f : Ω → β) (g : Ω → γ) :
    condEntOn s f g = ∑ c, probOn s g c * entOn {x ∈ s | g x = c} f := by
  rw [condEntOn]
  refine sum_subset (subset_univ _) fun c _ hc => ?_
  simp [probOn_eq_zero_of_not_mem hc]

theorem condEntOn_bool_univ [Fintype γ] (s : Finset Ω) (f : Ω → Bool) (g : Ω → γ) :
    condEntOn s f g = ∑ c, probOn s g c * binEnt2 (probOn {x ∈ s | g x = c} f true) := by
  rw [condEntOn_eq_sum_univ]
  simp only [entOn_bool]

end P1Entropy
