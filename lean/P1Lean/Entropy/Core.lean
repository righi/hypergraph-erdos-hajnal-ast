import Mathlib

/-!
# Shannon entropy for functions of a uniformly random point of a finite set (core)

Everything here is relative to a finite set `s : Finset Ω` carrying the uniform
distribution.  A "random variable" is any function `f : Ω → β` with `DecidableEq β`.
All entropies are in **bits** (`Real.logb 2`).

* `probOn s f b`   : `Pr[f = b]`, i.e. `#{x ∈ s | f x = b} / #s`.
* `entOn s f`      : `H(f) = ∑_{b ∈ f(s)} p_b · log₂ (1 / p_b)`.
* `condEntOn s f g`: `H(f | g) = ∑_{c ∈ g(s)} Pr[g = c] · H(f | g = c)`, where conditioning on
  `g = c` means the uniform distribution on the fibre `{x ∈ s | g x = c}`.

The joint variable `(f, g)` is the pair map `fun x => (f x, g x)`.

The main technical device is the "expectation form" of both entropies
(`entOn_eq_avg`, `condEntOn_eq_avg`), in terms of `cntAt s f ω = #{x ∈ s | f x = f ω}`.
-/

open Finset Real

set_option linter.unusedSectionVars false

namespace P1Entropy

variable {Ω β γ δ ε : Type*} [DecidableEq β] [DecidableEq γ] [DecidableEq δ] [DecidableEq ε]

/-! ### Definitions -/

/-- Number of points of `s` in the same `f`-fibre as `ω`. -/
def cntAt (s : Finset Ω) (f : Ω → β) (ω : Ω) : ℕ := #{x ∈ s | f x = f ω}

/-- `Pr[f = b]` for the uniform distribution on `s`. -/
noncomputable def probOn (s : Finset Ω) (f : Ω → β) (b : β) : ℝ :=
  (#{x ∈ s | f x = b} : ℝ) / #s

/-- Shannon entropy (in bits) of `f` under the uniform distribution on `s`. -/
noncomputable def entOn (s : Finset Ω) (f : Ω → β) : ℝ :=
  ∑ b ∈ s.image f, probOn s f b * logb 2 (1 / probOn s f b)

/-- Conditional entropy `H(f | g)` (in bits) under the uniform distribution on `s`. -/
noncomputable def condEntOn (s : Finset Ω) (f : Ω → β) (g : Ω → γ) : ℝ :=
  ∑ c ∈ s.image g, probOn s g c * entOn {x ∈ s | g x = c} f

/-- `f` determines `g` on `s`: `g` is a function of `f` on `s`. -/
def Determines (s : Finset Ω) (f : Ω → β) (g : Ω → γ) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, f x = f y → g x = g y

/-! ### Elementary facts -/

lemma probOn_nonneg (s : Finset Ω) (f : Ω → β) (b : β) : 0 ≤ probOn s f b := by
  unfold probOn; positivity

lemma probOn_le_one (s : Finset Ω) (f : Ω → β) (b : β) : probOn s f b ≤ 1 := by
  unfold probOn
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  · rw [div_le_one (by exact_mod_cast hs.card_pos)]
    exact_mod_cast card_filter_le _ _

lemma probOn_pos {s : Finset Ω} {f : Ω → β} {ω : Ω} (hω : ω ∈ s) : 0 < probOn s f (f ω) := by
  unfold probOn
  have h1 : 0 < #{x ∈ s | f x = f ω} := card_pos.2 ⟨ω, by simp [hω]⟩
  have h2 : 0 < #s := card_pos.2 ⟨ω, hω⟩
  positivity

lemma sum_probOn (s : Finset Ω) (hs : s.Nonempty) (f : Ω → β) :
    ∑ b ∈ s.image f, probOn s f b = 1 := by
  unfold probOn
  rw [← sum_div, div_eq_one_iff_eq (by exact_mod_cast hs.card_pos.ne')]
  exact_mod_cast (card_eq_sum_card_image f s).symm

lemma cntAt_pos {s : Finset Ω} (f : Ω → β) {ω : Ω} (hω : ω ∈ s) : 0 < cntAt s f ω :=
  card_pos.2 ⟨ω, by simp [hω]⟩

lemma cntAt_le_card (s : Finset Ω) (f : Ω → β) (ω : Ω) : cntAt s f ω ≤ #s :=
  card_filter_le _ _

lemma cntAt_le_of_determines {s : Finset Ω} {f : Ω → β} {g : Ω → γ} (h : Determines s f g)
    {ω : Ω} (hω : ω ∈ s) : cntAt s f ω ≤ cntAt s g ω := by
  unfold cntAt
  refine card_le_card fun x hx => ?_
  simp only [mem_filter] at hx ⊢
  exact ⟨hx.1, h x hx.1 ω hω hx.2⟩

lemma cntAt_congr {s : Finset Ω} {f : Ω → β} {g : Ω → γ} {ω : Ω}
    (h : ∀ x ∈ s, f x = f ω ↔ g x = g ω) : cntAt s f ω = cntAt s g ω := by
  unfold cntAt
  congr 1
  exact filter_congr h

lemma cntAt_filter {s : Finset Ω} (f : Ω → β) (g : Ω → γ) {ω : Ω} {c : γ} (hc : g ω = c) :
    cntAt {x ∈ s | g x = c} f ω = cntAt s (fun x => (f x, g x)) ω := by
  unfold cntAt
  rw [filter_filter]
  congr 1
  refine filter_congr fun x _ => ?_
  simp [hc, and_comm]

lemma determines_refl (s : Finset Ω) (f : Ω → β) : Determines s f f := fun _ _ _ _ h => h

lemma determines_comp (s : Finset Ω) (f : Ω → β) (φ : β → γ) : Determines s f (φ ∘ f) :=
  fun _ _ _ _ h => by simp [h]

lemma Determines.trans {s : Finset Ω} {f : Ω → β} {g : Ω → γ} {k : Ω → δ}
    (h1 : Determines s f g) (h2 : Determines s g k) : Determines s f k :=
  fun x hx y hy h => h2 x hx y hy (h1 x hx y hy h)

lemma determines_pair_left (s : Finset Ω) (f : Ω → β) (g : Ω → γ) :
    Determines s (fun x => (f x, g x)) f := fun _ _ _ _ h => (Prod.mk.inj h).1

lemma determines_pair_right (s : Finset Ω) (f : Ω → β) (g : Ω → γ) :
    Determines s (fun x => (f x, g x)) g := fun _ _ _ _ h => (Prod.mk.inj h).2

lemma Determines.pair {s : Finset Ω} {f : Ω → β} {g : Ω → γ} {k : Ω → δ}
    (h1 : Determines s f g) (h2 : Determines s f k) : Determines s f (fun x => (g x, k x)) :=
  fun x hx y hy h => by simp [h1 x hx y hy h, h2 x hx y hy h]

/-- `logb 2 x ≤ (x - 1) / log 2` for `x > 0`. -/
lemma logb_two_le_sub_one {x : ℝ} (hx : 0 < x) : logb 2 x ≤ (x - 1) / log 2 := by
  rw [← log_div_log]
  exact div_le_div_of_nonneg_right (log_le_sub_one_of_pos hx) (log_pos one_lt_two).le

lemma logb_div_eq_add {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    logb 2 (a / c) = logb 2 (a / b) + logb 2 (b / c) := by
  rw [← logb_mul (by positivity) (by positivity)]
  congr 1
  field_simp

/-! ### Expectation forms -/

/-- Averaging over `s` equals the `Pr[g = c]`-weighted average of the averages over the fibres. -/
lemma avg_fiberwise (s : Finset Ω) (g : Ω → γ) (F : Ω → ℝ) :
    (∑ ω ∈ s, F ω) / #s =
      ∑ c ∈ s.image g, probOn s g c * ((∑ ω ∈ {x ∈ s | g x = c}, F ω) / #{x ∈ s | g x = c}) := by
  rw [← sum_fiberwise_of_maps_to (g := g) (t := s.image g) (fun x hx => mem_image_of_mem g hx),
    sum_div]
  refine sum_congr rfl fun c hc => ?_
  have hpos : (0 : ℝ) < #{x ∈ s | g x = c} := by
    obtain ⟨ω, hω, rfl⟩ := mem_image.1 hc
    exact_mod_cast card_pos.2 ⟨ω, by simp [hω]⟩
  rw [probOn]
  field_simp

/-- Expectation form of the entropy: `H(f) = E log₂ (1 / Pr[f = f(ω)])`. -/
lemma entOn_eq_avg (s : Finset Ω) (f : Ω → β) :
    entOn s f = (∑ ω ∈ s, logb 2 ((#s : ℝ) / cntAt s f ω)) / #s := by
  unfold entOn probOn cntAt
  have := sum_comp (s := s) (fun b => logb 2 ((#s : ℝ) / #{x ∈ s | f x = b})) f
  simp only at this
  rw [this, sum_div]
  refine sum_congr rfl fun b _ => ?_
  rw [one_div_div, nsmul_eq_mul]
  ring

lemma entOn_eq_avg' (s : Finset Ω) (f : Ω → β) :
    entOn s f = (∑ ω ∈ s, -logb 2 (probOn s f (f ω))) / #s := by
  rw [entOn_eq_avg]
  congr 1
  refine sum_congr rfl fun ω _ => ?_
  rw [← logb_inv, probOn, inv_div]
  rfl

/-- Expectation form of the conditional entropy. -/
lemma condEntOn_eq_avg (s : Finset Ω) (f : Ω → β) (g : Ω → γ) :
    condEntOn s f g =
      (∑ ω ∈ s, logb 2 ((cntAt s g ω : ℝ) / cntAt s (fun x => (f x, g x)) ω)) / #s := by
  rw [avg_fiberwise s g, condEntOn]
  refine sum_congr rfl fun c _ => ?_
  rw [entOn_eq_avg]
  congr 2
  refine sum_congr rfl fun ω hω => ?_
  have hgω : g ω = c := (mem_filter.1 hω).2
  rw [cntAt_filter f g hgω]
  congr 3
  simp [cntAt, hgω]

/-! ### Nonnegativity and the chain rule -/

lemma entOn_nonneg (s : Finset Ω) (f : Ω → β) : 0 ≤ entOn s f := by
  rw [entOn_eq_avg]
  refine div_nonneg (sum_nonneg fun ω hω => logb_nonneg one_lt_two ?_) (by positivity)
  rw [one_le_div (by exact_mod_cast cntAt_pos f hω)]
  exact_mod_cast cntAt_le_card s f ω

lemma condEntOn_nonneg (s : Finset Ω) (f : Ω → β) (g : Ω → γ) : 0 ≤ condEntOn s f g := by
  rw [condEntOn_eq_avg]
  refine div_nonneg (sum_nonneg fun ω hω => logb_nonneg one_lt_two ?_) (by positivity)
  rw [one_le_div (by exact_mod_cast cntAt_pos _ hω)]
  exact_mod_cast cntAt_le_of_determines (determines_pair_right s f g) hω

/-- **(E2)** Chain rule: `H(f, g) = H(g) + H(f | g)`. -/
theorem entOn_pair (s : Finset Ω) (f : Ω → β) (g : Ω → γ) :
    entOn s (fun x => (f x, g x)) = entOn s g + condEntOn s f g := by
  rw [entOn_eq_avg, entOn_eq_avg, condEntOn_eq_avg, ← add_div, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun ω hω => ?_
  exact logb_div_eq_add (by exact_mod_cast card_pos.2 ⟨ω, hω⟩)
    (by exact_mod_cast cntAt_pos g hω) (by exact_mod_cast cntAt_pos _ hω)

/-- **(E2)** Conditional chain rule: `H((f, f') | g) = H(f' | g) + H(f | (g, f'))`. -/
theorem condEntOn_pair_left (s : Finset Ω) (f : Ω → β) (f' : Ω → δ) (g : Ω → γ) :
    condEntOn s (fun x => (f x, f' x)) g =
      condEntOn s f' g + condEntOn s f (fun x => (g x, f' x)) := by
  rw [condEntOn_eq_avg, condEntOn_eq_avg, condEntOn_eq_avg, ← add_div, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun ω hω => ?_
  have e1 : cntAt s (fun x => (g x, f' x)) ω = cntAt s (fun x => (f' x, g x)) ω :=
    cntAt_congr fun x _ => by simp [and_comm]
  have e2 : cntAt s (fun x => (f x, g x, f' x)) ω = cntAt s (fun x => ((f x, f' x), g x)) ω :=
    cntAt_congr fun x _ => by simp [and_comm, and_left_comm]
  rw [e1, e2]
  exact logb_div_eq_add (by exact_mod_cast cntAt_pos g hω)
    (by exact_mod_cast cntAt_pos _ hω) (by exact_mod_cast cntAt_pos _ hω)

/-! ### Invariance under relabelling of fibres -/

theorem entOn_congr {s : Finset Ω} {f : Ω → β} {f' : Ω → γ}
    (h : ∀ x ∈ s, ∀ y ∈ s, f x = f y ↔ f' x = f' y) : entOn s f = entOn s f' := by
  rw [entOn_eq_avg, entOn_eq_avg]
  congr 1
  refine sum_congr rfl fun ω hω => ?_
  rw [cntAt_congr (fun x hx => h x hx ω hω)]

theorem entOn_congr_of_determines {s : Finset Ω} {f : Ω → β} {f' : Ω → γ}
    (h1 : Determines s f f') (h2 : Determines s f' f) : entOn s f = entOn s f' :=
  entOn_congr fun x hx y hy => ⟨h1 x hx y hy, h2 x hx y hy⟩

theorem condEntOn_congr {s : Finset Ω} {f : Ω → β} {f' : Ω → δ} {g : Ω → γ} {g' : Ω → ε}
    (hg : ∀ x ∈ s, ∀ y ∈ s, g x = g y ↔ g' x = g' y)
    (hf : ∀ x ∈ s, ∀ y ∈ s, g x = g y → (f x = f y ↔ f' x = f' y)) :
    condEntOn s f g = condEntOn s f' g' := by
  rw [condEntOn_eq_avg, condEntOn_eq_avg]
  congr 1
  refine sum_congr rfl fun ω hω => ?_
  rw [cntAt_congr (fun x hx => hg x hx ω hω)]
  congr 3
  refine cntAt_congr fun x hx => ?_
  simp only [Prod.mk.injEq]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨(hf x hx ω hω h2).1 h1, (hg x hx ω hω).1 h2⟩
  · rintro ⟨h1, h2⟩
    have h2' := (hg x hx ω hω).2 h2
    exact ⟨(hf x hx ω hω h2').2 h1, h2'⟩

theorem condEntOn_congr_right {s : Finset Ω} (f : Ω → β) {g : Ω → γ} {g' : Ω → ε}
    (h1 : Determines s g g') (h2 : Determines s g' g) : condEntOn s f g = condEntOn s f g' :=
  condEntOn_congr (fun x hx y hy => ⟨h1 x hx y hy, h2 x hx y hy⟩) fun _ _ _ _ _ => Iff.rfl

/-! ### Conditioning on a constant; constant variables -/

theorem condEntOn_const (s : Finset Ω) (f : Ω → β) (c : γ) :
    condEntOn s f (fun _ => c) = entOn s f := by
  rw [condEntOn_eq_avg, entOn_eq_avg]
  congr 1
  refine sum_congr rfl fun ω _ => ?_
  congr 3
  · simp [cntAt]
  · exact cntAt_congr fun x _ => by simp

theorem condEntOn_of_determines_zero {s : Finset Ω} {f : Ω → β} {g : Ω → γ}
    (h : Determines s g f) : condEntOn s f g = 0 := by
  rw [condEntOn_eq_avg]
  convert zero_div _
  refine sum_eq_zero fun ω hω => ?_
  rw [cntAt_congr (g := g) (fun x hx => ⟨fun h' => (Prod.mk.inj h').2,
    fun h' => Prod.ext (h x hx ω hω h') h'⟩)]
  rw [div_self (by exact_mod_cast (cntAt_pos g hω).ne'), logb_one]

theorem entOn_of_const {s : Finset Ω} {f : Ω → β} (h : ∀ x ∈ s, ∀ y ∈ s, f x = f y) :
    entOn s f = 0 := by
  rw [← condEntOn_const s f (0 : ℕ)]
  exact condEntOn_of_determines_zero fun x hx y hy _ => h x hx y hy

/-! ### Gibbs' inequality: conditioning reduces entropy -/

lemma sum_ratio_le (s : Finset Ω) (f : Ω → β) (g : Ω → γ) :
    ∑ ω ∈ s, ((cntAt s f ω : ℝ) * cntAt s g ω) / cntAt s (fun x => (f x, g x)) ω ≤ (#s : ℝ) ^ 2 := by
  set h : Ω → β × γ := fun x => (f x, g x)
  set Φ : β × γ → ℝ := fun p =>
    ((#{x ∈ s | f x = p.1} : ℝ) * #{x ∈ s | g x = p.2}) / #{x ∈ s | h x = p}
  have hsum : ∑ ω ∈ s, ((cntAt s f ω : ℝ) * cntAt s g ω) / cntAt s h ω = ∑ ω ∈ s, Φ (h ω) := rfl
  rw [hsum, sum_comp]
  calc ∑ p ∈ s.image h, #{a ∈ s | h a = p} • Φ p
      = ∑ p ∈ s.image h, ((#{x ∈ s | f x = p.1} : ℝ) * #{x ∈ s | g x = p.2}) := by
        refine sum_congr rfl fun p hp => ?_
        obtain ⟨ω, hω, rfl⟩ := mem_image.1 hp
        have : (0 : ℝ) < #{a ∈ s | h a = h ω} := by exact_mod_cast card_pos.2 ⟨ω, by simp [hω]⟩
        simp only [Φ, nsmul_eq_mul]
        field_simp
    _ ≤ ∑ p ∈ s.image f ×ˢ s.image g, ((#{x ∈ s | f x = p.1} : ℝ) * #{x ∈ s | g x = p.2}) := by
        refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity
        intro p hp
        obtain ⟨ω, hω, rfl⟩ := mem_image.1 hp
        exact mem_product.2 ⟨mem_image_of_mem f hω, mem_image_of_mem g hω⟩
    _ = (#s : ℝ) ^ 2 := by
        rw [sum_product]
        simp only []
        rw [← sum_mul_sum, sq]
        have := card_eq_sum_card_image f s
        have := card_eq_sum_card_image g s
        congr 1 <;> exact_mod_cast (by assumption : _ = _).symm

/-- **(E3)** `H(f | g) ≤ H(f)`. -/
theorem condEntOn_le_entOn (s : Finset Ω) (f : Ω → β) (g : Ω → γ) :
    condEntOn s f g ≤ entOn s f := by
  rw [condEntOn_eq_avg, entOn_eq_avg]
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  have hn : (0 : ℝ) < #s := by exact_mod_cast hs.card_pos
  have hl : 0 < log 2 := log_pos one_lt_two
  refine div_le_div_of_nonneg_right ?_ hn.le
  rw [← sub_nonpos, ← sum_sub_distrib]
  have key : ∀ ω ∈ s, logb 2 ((cntAt s g ω : ℝ) / cntAt s (fun x => (f x, g x)) ω) -
      logb 2 ((#s : ℝ) / cntAt s f ω) ≤
      (((cntAt s f ω : ℝ) * cntAt s g ω) / cntAt s (fun x => (f x, g x)) ω / #s - 1) / log 2 := by
    intro ω hω
    have a1 : (0 : ℝ) < cntAt s f ω := by exact_mod_cast cntAt_pos f hω
    have a2 : (0 : ℝ) < cntAt s g ω := by exact_mod_cast cntAt_pos g hω
    have a3 : (0 : ℝ) < cntAt s (fun x => (f x, g x)) ω := by exact_mod_cast cntAt_pos _ hω
    rw [← logb_div (by positivity) (by positivity)]
    convert logb_two_le_sub_one (x := ((cntAt s f ω : ℝ) * cntAt s g ω) /
      cntAt s (fun x => (f x, g x)) ω / #s) (by positivity) using 2
    field_simp
  refine (sum_le_sum key).trans ?_
  rw [← sum_div, sum_sub_distrib, ← sum_div, sum_const, nsmul_eq_mul, mul_one]
  refine div_nonpos_of_nonpos_of_nonneg ?_ hl.le
  rw [sub_nonpos, div_le_iff₀ hn]
  nlinarith [sum_ratio_le s f g]

/-- Decomposition of conditioning on a pair along the fibres of the first coordinate. -/
theorem condEntOn_pair_right_eq (s : Finset Ω) (f : Ω → β) (g : Ω → γ) (g' : Ω → δ) :
    condEntOn s f (fun x => (g x, g' x)) =
      ∑ c ∈ s.image g, probOn s g c * condEntOn {x ∈ s | g x = c} f g' := by
  rw [condEntOn_eq_avg, avg_fiberwise s g]
  refine sum_congr rfl fun c _ => ?_
  rw [condEntOn_eq_avg]
  congr 2
  refine sum_congr rfl fun ω hω => ?_
  have hgω : g ω = c := (mem_filter.1 hω).2
  rw [cntAt_filter _ g hgω, cntAt_filter _ g hgω]
  congr 3
  · exact cntAt_congr fun x _ => by simp [and_comm]
  · exact cntAt_congr fun x _ => by simp [and_comm, and_left_comm]

/-- **(E3)** `H(f | g, g') ≤ H(f | g)`. -/
theorem condEntOn_pair_le (s : Finset Ω) (f : Ω → β) (g : Ω → γ) (g' : Ω → δ) :
    condEntOn s f (fun x => (g x, g' x)) ≤ condEntOn s f g := by
  rw [condEntOn_pair_right_eq, condEntOn]
  exact sum_le_sum fun c _ =>
    mul_le_mul_of_nonneg_left (condEntOn_le_entOn _ _ _) (probOn_nonneg _ _ _)

/-! ### Data processing **(E4)** -/

/-- If `f` determines `f'` then `H(f') ≤ H(f)`. -/
theorem entOn_le_of_determines {s : Finset Ω} {f : Ω → β} {f' : Ω → γ}
    (h : Determines s f f') : entOn s f' ≤ entOn s f := by
  have e : entOn s f = entOn s (fun x => (f x, f' x)) :=
    entOn_congr_of_determines ((determines_refl s f).pair h) (determines_pair_left s f f')
  rw [e, entOn_pair]
  linarith [condEntOn_nonneg s f f']

theorem entOn_comp_le (s : Finset Ω) (f : Ω → β) (φ : β → γ) : entOn s (φ ∘ f) ≤ entOn s f :=
  entOn_le_of_determines (determines_comp s f φ)

/-- If `g` determines `g'` then `H(f | g) ≤ H(f | g')`. -/
theorem condEntOn_le_of_determines (s : Finset Ω) (f : Ω → β) {g : Ω → γ} {g' : Ω → δ}
    (h : Determines s g g') : condEntOn s f g ≤ condEntOn s f g' := by
  rw [condEntOn_congr_right f (h.pair (determines_refl s g)) (determines_pair_right s g' g)]
  exact condEntOn_pair_le s f g' g

theorem condEntOn_le_comp (s : Finset Ω) (f : Ω → β) (g : Ω → γ) (ψ : γ → δ) :
    condEntOn s f g ≤ condEntOn s f (ψ ∘ g) :=
  condEntOn_le_of_determines s f (determines_comp s g ψ)

theorem condEntOn_pair_comp (s : Finset Ω) (f : Ω → β) (g : Ω → γ) (ψ : γ → δ) :
    condEntOn s f g = condEntOn s f (fun x => (g x, ψ (g x))) :=
  condEntOn_congr_right f ((determines_refl s g).pair (determines_comp s g ψ))
    (determines_pair_left s g _)

/-- If (given `g`) `f` determines `f'`, then `H(f' | g) ≤ H(f | g)`. -/
theorem condEntOn_le_of_determines_left (s : Finset Ω) {f : Ω → β} {f' : Ω → δ} (g : Ω → γ)
    (h : Determines s (fun x => (f x, g x)) f') : condEntOn s f' g ≤ condEntOn s f g := by
  have e : condEntOn s f g = condEntOn s (fun x => (f x, f' x)) g := by
    refine condEntOn_congr (fun _ _ _ _ => Iff.rfl) fun x hx y hy hg => ?_
    constructor
    · intro hf; exact Prod.ext hf (h x hx y hy (by simp [hf, hg]))
    · intro hf; exact (Prod.mk.inj hf).1
  rw [e, condEntOn_pair_left]
  linarith [condEntOn_nonneg s f (fun x => (g x, f' x))]

theorem condEntOn_comp_le (s : Finset Ω) (f : Ω → β) (g : Ω → γ) (φ : β → δ) :
    condEntOn s (φ ∘ f) g ≤ condEntOn s f g :=
  condEntOn_le_of_determines_left s g fun _ _ _ _ h => by simp [(Prod.mk.inj h).1]

/-! ### (E1) maximal entropy -/

/-- **(E1)** `H(f) ≤ log₂ |supp f|`. -/
theorem entOn_le_logb_card_image (s : Finset Ω) (f : Ω → β) :
    entOn s f ≤ logb 2 (#(s.image f)) := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp [entOn]
  set m : ℝ := ((#(s.image f) : ℕ) : ℝ)
  have hm : 0 < m := by simp only [m]; exact_mod_cast (hs.image f).card_pos
  have hl : 0 < log 2 := log_pos one_lt_two
  rw [← sub_nonpos]
  have hsum := sum_probOn s hs f
  have hlm : logb 2 m = ∑ b ∈ s.image f, probOn s f b * logb 2 m := by
    rw [← sum_mul, hsum, one_mul]
  calc entOn s f - logb 2 m
      = ∑ b ∈ s.image f, probOn s f b * logb 2 (1 / (probOn s f b * m)) := by
        rw [hlm, entOn, ← sum_sub_distrib]
        refine sum_congr rfl fun b hb => ?_
        obtain ⟨ω, hω, rfl⟩ := mem_image.1 hb
        have := probOn_pos (f := f) hω
        rw [← div_div, logb_div (by positivity) hm.ne']
        ring
    _ ≤ ∑ b ∈ s.image f, probOn s f b * ((1 / (probOn s f b * m) - 1) / log 2) := by
        refine sum_le_sum fun b hb => ?_
        obtain ⟨ω, hω, rfl⟩ := mem_image.1 hb
        have := probOn_pos (f := f) hω
        exact mul_le_mul_of_nonneg_left (logb_two_le_sub_one (by positivity)) this.le
    _ = ∑ b ∈ s.image f, (1 / m - probOn s f b) / log 2 := by
        refine sum_congr rfl fun b hb => ?_
        obtain ⟨ω, hω, rfl⟩ := mem_image.1 hb
        have := probOn_pos (f := f) hω
        field_simp
    _ = 0 := by
        rw [← sum_div, sum_sub_distrib, hsum, sum_const, nsmul_eq_mul]
        simp only [m]
        field_simp
        ring

end P1Entropy
