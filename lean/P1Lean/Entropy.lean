import P1Lean.Entropy.Core
import P1Lean.Entropy.Vector
import P1Lean.Entropy.Binary

/-!
# Shannon entropy (in bits) of functions of a uniform random element of a finite type

`Ω` is a `Fintype` carrying the uniform distribution; a random variable is a function
`f : Ω → β` with `DecidableEq β`.  The definitions are the `s = univ` cases of the `Finset`-relative
notions of `P1Lean.Entropy.Core` (which are needed anyway, since conditioning on `g = c` is the
uniform distribution on the fibre `{x | g x = c}`).

* `prob f b = Pr[f = b]`, `condProb f b g c = Pr[f = b | g = c]`
* `entropy f = ∑_{b ∈ range} p_b log₂ (1/p_b)`
* `condEntropy f g = ∑_{c ∈ range g} Pr[g = c] · H(f | g = c)`
* joint variable `(f, g)` = `fun x => (f x, g x)`.

Facts (E1)–(E5) and (1.1) of the paper are `entropy_le_logb_card_image`, `entropy_pair`,
`condEntropy_pair_left`, `condEntropy_pi_eq_sum`, `condEntropy_le_entropy`,
`condEntropy_pair_le`, `entropy_comp_le`, `condEntropy_le_comp`, `condEntropy_pair_comp`,
`condEntropy_bool`, `binEnt2_le_mul_logb`.
-/

open Finset Real

set_option linter.unusedSectionVars false

namespace P1Entropy

variable {Ω β γ δ ε ι : Type*} [Fintype Ω]
  [DecidableEq β] [DecidableEq γ] [DecidableEq δ] [DecidableEq ε]

/-- `Pr[f = b]` for `X` uniform on `Ω`. -/
noncomputable abbrev prob (f : Ω → β) (b : β) : ℝ := probOn univ f b

/-- `Pr[f = b | g = c]`. -/
noncomputable abbrev condProb (f : Ω → β) (b : β) (g : Ω → γ) (c : γ) : ℝ :=
  probOn {x | g x = c} f b

/-- Shannon entropy in bits. -/
noncomputable abbrev entropy (f : Ω → β) : ℝ := entOn univ f

/-- Conditional entropy in bits. -/
noncomputable abbrev condEntropy (f : Ω → β) (g : Ω → γ) : ℝ := condEntOn univ f g

lemma entropy_def (f : Ω → β) :
    entropy f = ∑ b ∈ univ.image f, prob f b * logb 2 (1 / prob f b) := rfl

lemma condEntropy_def (f : Ω → β) (g : Ω → γ) :
    condEntropy f g = ∑ c ∈ univ.image g, prob g c * entOn {x | g x = c} f := rfl

lemma prob_def (f : Ω → β) (b : β) :
    prob f b = (#{x | f x = b} : ℝ) / Fintype.card Ω := rfl

/-! ### Probabilities -/

lemma prob_nonneg (f : Ω → β) (b : β) : 0 ≤ prob f b := probOn_nonneg _ _ _
lemma prob_le_one (f : Ω → β) (b : β) : prob f b ≤ 1 := probOn_le_one _ _ _
lemma prob_pos (f : Ω → β) (ω : Ω) : 0 < prob f (f ω) := probOn_pos (mem_univ ω)

lemma sum_prob [Nonempty Ω] (f : Ω → β) : ∑ b ∈ univ.image f, prob f b = 1 :=
  sum_probOn _ univ_nonempty f

lemma sum_prob_univ [Nonempty Ω] [Fintype β] (f : Ω → β) : ∑ b, prob f b = 1 :=
  sum_probOn_univ _ univ_nonempty f

/-! ### Basic properties -/

/-- Expectation form: `H(f) = E[-log₂ Pr[f = f(X)]]`. -/
theorem entropy_eq_expect (f : Ω → β) :
    entropy f = (∑ ω, -logb 2 (prob f (f ω))) / Fintype.card Ω := by
  rw [entropy, entOn_eq_avg', card_univ]

theorem entropy_eq_sum_univ [Fintype β] (f : Ω → β) :
    entropy f = ∑ b, prob f b * logb 2 (1 / prob f b) := entOn_eq_sum_univ _ _

/-- Nats conversion: `H(f) · ln 2 = ∑_b negMulLog (p_b)`. -/
theorem entropy_mul_log_two (f : Ω → β) :
    entropy f * log 2 = ∑ b ∈ univ.image f, negMulLog (prob f b) := entOn_mul_log_two _ _

theorem entropy_nonneg (f : Ω → β) : 0 ≤ entropy f := entOn_nonneg _ _

theorem condEntropy_nonneg (f : Ω → β) (g : Ω → γ) : 0 ≤ condEntropy f g :=
  condEntOn_nonneg _ _ _

/-! ### (E1) -/

theorem entropy_le_logb_card_image (f : Ω → β) : entropy f ≤ logb 2 (#(univ.image f)) :=
  entOn_le_logb_card_image _ _

theorem entropy_le_logb_card [Fintype β] (f : Ω → β) : entropy f ≤ logb 2 (Fintype.card β) := by
  rcases (univ.image f).eq_empty_or_nonempty with h | h
  · rw [entropy, entOn, h, sum_empty]
    rcases Nat.eq_zero_or_pos (Fintype.card β) with h0 | h0
    · simp [h0]
    · exact logb_nonneg one_lt_two (by exact_mod_cast h0)
  · refine (entropy_le_logb_card_image f).trans (logb_le_logb_of_le one_lt_two
      (by exact_mod_cast h.card_pos) ?_)
    exact_mod_cast card_le_univ _

/-- A vector of `m` bits has entropy at most `m`. -/
theorem entropy_le_card_of_bool_vec [Fintype ι] [DecidableEq ι] (B : Ω → ι → Bool) :
    entropy B ≤ Fintype.card ι := by
  refine (entropy_le_logb_card B).trans_eq ?_
  rw [Fintype.card_fun, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat, logb_pow,
    logb_self_eq_one one_lt_two, mul_one]

/-- Uniform variables: `H(f) = log₂ |supp f|`. -/
theorem entropy_of_uniform (f : Ω → β)
    (h : ∀ b ∈ univ.image f, ∀ b' ∈ univ.image f, prob f b = prob f b') :
    entropy f = logb 2 (#(univ.image f)) := entOn_of_uniform _ _ h

theorem entropy_of_injective {f : Ω → β} (hf : Function.Injective f) :
    entropy f = logb 2 (Fintype.card Ω) := by
  rw [entropy, entOn_of_injOn hf.injOn, card_univ]

theorem entropy_id [DecidableEq Ω] : entropy (id : Ω → Ω) = logb 2 (Fintype.card Ω) :=
  entropy_of_injective Function.injective_id

theorem entropy_comp_of_injective (f : Ω → β) {φ : β → γ} (hφ : Function.Injective φ) :
    entropy (φ ∘ f) = entropy f := entOn_comp_of_injOn _ _ hφ.injOn

theorem entropy_congr {f : Ω → β} {f' : Ω → γ} (h : ∀ x y, f x = f y ↔ f' x = f' y) :
    entropy f = entropy f' := entOn_congr fun x _ y _ => h x y

theorem entropy_const (c : β) : entropy (fun _ : Ω => c) = 0 :=
  entOn_of_const fun _ _ _ _ => rfl

/-! ### (E2) chain rules -/

theorem entropy_pair (f : Ω → β) (g : Ω → γ) :
    entropy (fun x => (f x, g x)) = entropy g + condEntropy f g := entOn_pair _ _ _

theorem condEntropy_pair_left (f : Ω → β) (f' : Ω → δ) (g : Ω → γ) :
    condEntropy (fun x => (f x, f' x)) g =
      condEntropy f' g + condEntropy f (fun x => (g x, f' x)) :=
  condEntOn_pair_left _ _ _ _

theorem condEntropy_const (f : Ω → β) (c : γ) : condEntropy f (fun _ => c) = entropy f :=
  condEntOn_const _ _ _

theorem condEntropy_congr {f : Ω → β} {f' : Ω → δ} {g : Ω → γ} {g' : Ω → ε}
    (hg : ∀ x y, g x = g y ↔ g' x = g' y) (hf : ∀ x y, g x = g y → (f x = f y ↔ f' x = f' y)) :
    condEntropy f g = condEntropy f' g' :=
  condEntOn_congr (fun x _ y _ => hg x y) fun x _ y _ => hf x y

theorem condEntropy_eq_zero_of_determines {f : Ω → β} {g : Ω → γ} (h : Determines univ g f) :
    condEntropy f g = 0 := condEntOn_of_determines_zero h

/-! ### (E3) conditioning reduces entropy -/

theorem condEntropy_le_entropy (f : Ω → β) (g : Ω → γ) : condEntropy f g ≤ entropy f :=
  condEntOn_le_entOn _ _ _

theorem condEntropy_pair_le (f : Ω → β) (g : Ω → γ) (g' : Ω → δ) :
    condEntropy f (fun x => (g x, g' x)) ≤ condEntropy f g := condEntOn_pair_le _ _ _ _

/-- Conditioning on a pair, decomposed over the fibres of the first coordinate. -/
theorem condEntropy_pair_right_eq (f : Ω → β) (g : Ω → γ) (g' : Ω → δ) :
    condEntropy f (fun x => (g x, g' x)) =
      ∑ c ∈ univ.image g, prob g c * condEntOn {x | g x = c} f g' :=
  condEntOn_pair_right_eq _ _ _ _

/-! ### (E4) data processing -/

theorem entropy_le_of_determines {f : Ω → β} {f' : Ω → γ} (h : Determines univ f f') :
    entropy f' ≤ entropy f := entOn_le_of_determines h

theorem entropy_comp_le (f : Ω → β) (φ : β → γ) : entropy (φ ∘ f) ≤ entropy f :=
  entOn_comp_le _ _ _

theorem condEntropy_le_of_determines (f : Ω → β) {g : Ω → γ} {g' : Ω → δ}
    (h : Determines univ g g') : condEntropy f g ≤ condEntropy f g' :=
  condEntOn_le_of_determines _ f h

theorem condEntropy_le_comp (f : Ω → β) (g : Ω → γ) (ψ : γ → δ) :
    condEntropy f g ≤ condEntropy f (ψ ∘ g) := condEntOn_le_comp _ _ _ _

theorem condEntropy_pair_comp (f : Ω → β) (g : Ω → γ) (ψ : γ → δ) :
    condEntropy f g = condEntropy f (fun x => (g x, ψ (g x))) := condEntOn_pair_comp _ _ _ _

theorem condEntropy_le_of_determines_left {f : Ω → β} {f' : Ω → δ} (g : Ω → γ)
    (h : Determines univ (fun x => (f x, g x)) f') : condEntropy f' g ≤ condEntropy f g :=
  condEntOn_le_of_determines_left _ g h

theorem condEntropy_comp_le (f : Ω → β) (g : Ω → γ) (φ : β → δ) :
    condEntropy (φ ∘ f) g ≤ condEntropy f g := condEntOn_comp_le _ _ _ _

/-! ### Families: subadditivity and iterated chain rule -/

section Family
variable [Fintype ι] [DecidableEq ι]

theorem condEntropy_restr_le_sum (Z : ι → Ω → β) (W : Ω → γ) (I : Finset ι) :
    condEntropy (restr Z I) W ≤ ∑ i ∈ I, condEntropy (Z i) W :=
  condEntOn_restr_le_sum _ _ _ _

theorem condEntropy_pi_le_sum (Z : ι → Ω → β) (W : Ω → γ) :
    condEntropy (fun x i => Z i x) W ≤ ∑ i, condEntropy (Z i) W :=
  condEntOn_pi_le_sum _ _ _

theorem entropy_pi_le_sum (Z : ι → Ω → β) :
    entropy (fun x i => Z i x) ≤ ∑ i, entropy (Z i) := entOn_pi_le_sum _ _

theorem condEntropy_restr_eq_sum [LinearOrder ι] (Z : ι → Ω → β) (W : Ω → γ) (I : Finset ι) :
    condEntropy (restr Z I) W =
      ∑ i ∈ I, condEntropy (Z i) (fun x => (W x, restr Z {j ∈ I | j < i} x)) :=
  condEntOn_restr_eq_sum _ _ _ _

theorem condEntropy_pi_eq_sum [LinearOrder ι] (Z : ι → Ω → β) (W : Ω → γ) :
    condEntropy (fun x i => Z i x) W =
      ∑ i, condEntropy (Z i) (fun x => (W x, restr Z {j | j < i} x)) :=
  condEntOn_pi_eq_sum _ _ _

theorem entropy_pi_eq_sum [LinearOrder ι] (Z : ι → Ω → β) :
    entropy (fun x i => Z i x) = ∑ i, condEntropy (Z i) (restr Z {j | j < i}) :=
  entOn_pi_eq_sum _ _

end Family

/-! ### (E5) Boolean variables -/

theorem entropy_bool (f : Ω → Bool) : entropy f = binEnt2 (prob f true) := entOn_bool _ _

theorem condEntropy_bool (f : Ω → Bool) (g : Ω → γ) :
    condEntropy f g = ∑ c ∈ univ.image g, prob g c * binEnt2 (condProb f true g c) :=
  condEntOn_bool _ _ _

theorem condEntropy_bool_univ [Fintype γ] (f : Ω → Bool) (g : Ω → γ) :
    condEntropy f g = ∑ c, prob g c * binEnt2 (condProb f true g c) :=
  condEntOn_bool_univ _ _ _

end P1Entropy
