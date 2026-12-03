import P1Lean.Entropy.Core

/-!
# Entropy of families of random variables

For a family `Z : ι → Ω → β` and `I : Finset ι`, `restr Z I` is the random vector `(Z_i)_{i ∈ I}`,
encoded as `Ω → ι → Option β` (entries outside `I` are `none`).

* conditional and unconditional subadditivity: `H((Z_i)_{i∈I} | W) ≤ ∑_{i∈I} H(Z_i | W)`;
* iterated chain rule over a linearly ordered index type:
  `H((Z_i)_{i∈I} | W) = ∑_{i∈I} H(Z_i | W, Z_{<i})`.
-/

open Finset Real

set_option linter.unusedSectionVars false

namespace P1Entropy

variable {Ω β γ ι : Type*} [DecidableEq β] [DecidableEq γ] [Fintype ι] [DecidableEq ι]

/-- The random vector `(Z_i)_{i ∈ I}`. -/
def restr (Z : ι → Ω → β) (I : Finset ι) (x : Ω) : ι → Option β :=
  fun i => if i ∈ I then some (Z i x) else none

lemma restr_eq_iff (Z : ι → Ω → β) (I : Finset ι) (x y : Ω) :
    restr Z I x = restr Z I y ↔ ∀ i ∈ I, Z i x = Z i y := by
  constructor
  · intro h i hi
    have := congrFun h i
    simpa [restr, hi] using this
  · intro h
    funext i
    by_cases hi : i ∈ I <;> simp [restr, hi, h i]

lemma restr_insert_eq_iff (Z : ι → Ω → β) {a : ι} (I : Finset ι) (x y : Ω) :
    restr Z (insert a I) x = restr Z (insert a I) y ↔
      (Z a x = Z a y ∧ restr Z I x = restr Z I y) := by
  simp only [restr_eq_iff, mem_insert, forall_eq_or_imp]

lemma restr_univ_eq_iff (Z : ι → Ω → β) (x y : Ω) :
    restr Z univ x = restr Z univ y ↔ (fun i => Z i x) = (fun i => Z i y) := by
  rw [restr_eq_iff, funext_iff]
  simp

/-- One step of the chain rule for vectors. -/
lemma condEntOn_restr_insert (s : Finset Ω) (Z : ι → Ω → β) (W : Ω → γ) {a : ι}
    (I : Finset ι) :
    condEntOn s (restr Z (insert a I)) W =
      condEntOn s (restr Z I) W + condEntOn s (Z a) (fun x => (W x, restr Z I x)) := by
  rw [← condEntOn_pair_left]
  refine condEntOn_congr (fun _ _ _ _ => Iff.rfl) fun x _ y _ _ => ?_
  rw [restr_insert_eq_iff, Prod.mk.injEq]

lemma condEntOn_restr_empty (s : Finset Ω) (Z : ι → Ω → β) (W : Ω → γ) :
    condEntOn s (restr Z ∅) W = 0 :=
  condEntOn_of_determines_zero fun x _ y _ _ => by funext i; simp [restr]

/-- Conditional subadditivity: `H((Z_i)_{i∈I} | W) ≤ ∑_{i∈I} H(Z_i | W)`. -/
theorem condEntOn_restr_le_sum (s : Finset Ω) (Z : ι → Ω → β) (W : Ω → γ) (I : Finset ι) :
    condEntOn s (restr Z I) W ≤ ∑ i ∈ I, condEntOn s (Z i) W := by
  induction I using Finset.induction_on with
  | empty => simp [condEntOn_restr_empty]
  | insert a I ha ih =>
    rw [condEntOn_restr_insert, sum_insert ha]
    linarith [condEntOn_pair_le s (Z a) W (restr Z I)]

lemma condEntOn_pi_eq_restr (s : Finset Ω) (Z : ι → Ω → β) (W : Ω → γ) :
    condEntOn s (fun x i => Z i x) W = condEntOn s (restr Z univ) W :=
  condEntOn_congr (fun _ _ _ _ => Iff.rfl) fun x _ y _ _ => (restr_univ_eq_iff Z x y).symm

lemma entOn_pi_eq_restr (s : Finset Ω) (Z : ι → Ω → β) :
    entOn s (fun x i => Z i x) = entOn s (restr Z univ) :=
  entOn_congr fun x _ y _ => (restr_univ_eq_iff Z x y).symm

/-- Conditional subadditivity for the full vector `(Z_i)_{i : ι}`. -/
theorem condEntOn_pi_le_sum (s : Finset Ω) (Z : ι → Ω → β) (W : Ω → γ) :
    condEntOn s (fun x i => Z i x) W ≤ ∑ i, condEntOn s (Z i) W := by
  rw [condEntOn_pi_eq_restr]
  exact condEntOn_restr_le_sum s Z W univ

/-- Subadditivity: `H(Z_1, …, Z_m) ≤ ∑ H(Z_i)`. -/
theorem entOn_pi_le_sum (s : Finset Ω) (Z : ι → Ω → β) :
    entOn s (fun x i => Z i x) ≤ ∑ i, entOn s (Z i) := by
  have := condEntOn_pi_le_sum s Z (fun _ => (0 : ℕ))
  simpa only [condEntOn_const] using this

/-- Iterated chain rule: `H((Z_i)_{i∈I} | W) = ∑_{i∈I} H(Z_i | W, (Z_j)_{j ∈ I, j < i})`. -/
theorem condEntOn_restr_eq_sum [LinearOrder ι] (s : Finset Ω) (Z : ι → Ω → β) (W : Ω → γ)
    (I : Finset ι) :
    condEntOn s (restr Z I) W =
      ∑ i ∈ I, condEntOn s (Z i) (fun x => (W x, restr Z {j ∈ I | j < i} x)) := by
  induction I using Finset.induction_on_max with
  | empty => simp [condEntOn_restr_empty]
  | insert a I hlt ih =>
    have ha : a ∉ I := fun h => lt_irrefl a (hlt a h)
    rw [condEntOn_restr_insert, sum_insert ha, ih, add_comm]
    congr 1
    · have : ({j ∈ insert a I | j < a} : Finset ι) = I := by
        ext j
        simp only [mem_filter, mem_insert]
        constructor
        · rintro ⟨rfl | h, h'⟩
          · exact absurd h' (lt_irrefl _)
          · exact h
        · intro h; exact ⟨Or.inr h, hlt j h⟩
      rw [this]
    · refine sum_congr rfl fun i hi => ?_
      have : ({j ∈ insert a I | j < i} : Finset ι) = {j ∈ I | j < i} := by
        ext j
        simp only [mem_filter, mem_insert]
        constructor
        · rintro ⟨rfl | h, h'⟩
          · exact absurd (h'.trans (hlt i hi)) (lt_irrefl _)
          · exact ⟨h, h'⟩
        · rintro ⟨h, h'⟩; exact ⟨Or.inr h, h'⟩
      rw [this]

/-- Iterated chain rule for the full vector:
`H(Z_1, …, Z_m | W) = ∑_j H(Z_j | W, Z_{<j})`. -/
theorem condEntOn_pi_eq_sum [LinearOrder ι] (s : Finset Ω) (Z : ι → Ω → β) (W : Ω → γ) :
    condEntOn s (fun x i => Z i x) W =
      ∑ i, condEntOn s (Z i) (fun x => (W x, restr Z {j | j < i} x)) := by
  rw [condEntOn_pi_eq_restr, condEntOn_restr_eq_sum]

/-- Iterated chain rule, unconditional form. -/
theorem entOn_pi_eq_sum [LinearOrder ι] (s : Finset Ω) (Z : ι → Ω → β) :
    entOn s (fun x i => Z i x) = ∑ i, condEntOn s (Z i) (restr Z {j | j < i}) := by
  rw [← condEntOn_const s _ (0 : ℕ), condEntOn_pi_eq_sum]
  refine sum_congr rfl fun i _ => ?_
  exact condEntOn_congr_right _ (determines_pair_right s _ _)
    (fun x _ y _ h => by simp [h])

end P1Entropy
