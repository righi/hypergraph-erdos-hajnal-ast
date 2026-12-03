import P1Lean.Statements
import P1Lean.TheoremD
import P1Lean.Theorem1
import P1Lean.Lemma61
import P1Lean.Pattern.Lemma22

/-! # Final assembly: the main results of proof-v3 with all hypotheses discharged.
The statement *types* are those of `Statements.lean` (checked by elaboration); the proofs use only
the sorry-free files. `#print axioms` at the end must show no `sorryAx`. -/
namespace P1
open Filter Asymptotics

theorem cor2_proved : Cor2Stmt := fun {_} _ k N t hk V hV hN P hP G hGS σ η hσ0 hσ hη hη2 hNk ht2 htN hyp =>
  corollary2_of lemma22 k N t hk V hV hN P hP G hGS σ η hσ0 hσ hη hη2 hNk ht2 htN hyp
theorem lemma61_proved : Lemma61Stmt := fun k f hk hf F hF ρ hρ0 hρ {_} _ _ H hH hn hdH hdHc =>
  lemma61' k f hk hf F hF ρ hρ0 hρ H hH hn hdH hdHc

theorem theoremD_final (r f : ℕ) (hr : 2 ≤ r) (hf : r ≤ f) (F : Finset (Finset (Fin f)))
    (hF : IsUniform r F) :
    ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → ∀ H : Finset (Finset (Fin n)), IsUniform r H →
      ¬ HasInducedCopy r F H →
        ContainsK r ⌊Real.logb 2 n ^ expB r (f.choose r)⌋₊ H ∨
        ContainsK r ⌊Real.logb 2 n ^ expB r (f.choose r)⌋₊ (compl r H) :=
  theoremD_of cor2_proved lemma61_proved r f hr hf F hF

theorem theoremD_ramsey_final (r f : ℕ) (hr : 2 ≤ r) (hf : r ≤ f) (F : Finset (Finset (Fin f)))
    (hF : IsUniform r F) :
    ∃ t₀ : ℕ, ∀ t, t₀ ≤ t → ∀ n, RamseyWitness r F t n →
      Real.logb 2 n < ((t : ℝ) + 1) ^ ((r : ℝ) - 1 - saveC r (f.choose r)) :=
  theoremD_ramsey_of cor2_proved lemma61_proved r f hr hf F hF

theorem theoremD_ramseyR_final (r f : ℕ) (hr : 2 ≤ r) (hf : r ≤ f) (F : Finset (Finset (Fin f)))
    (hF : IsUniform r F) :
    ∃ t₀ : ℕ, ∀ t, t₀ ≤ t → BddAbove {n | RamseyWitness r F t n} ∧
      Real.logb 2 (ramseyR r F t) < ((t : ℝ) + 1) ^ ((r : ℝ) - 1 - saveC r (f.choose r)) :=
  theoremD_ramseyR_of cor2_proved lemma61_proved r f hr hf F hF

theorem theoremC_final (r f : ℕ) (hr : 2 ≤ r) (F : Finset (Finset (Fin f))) (hF : IsUniform r F)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ t₀ : ℕ, ∀ t, t₀ ≤ t → ∀ n, RamseyWitness r F t n →
      Real.logb 2 n ≤ δ * (t : ℝ) ^ (r - 1) :=
  theoremC_of cor2_proved lemma61_proved r f hr F hF δ hδ

theorem theoremC_littleO_final (r f : ℕ) (hr : 2 ≤ r) (F : Finset (Finset (Fin f)))
    (hF : IsUniform r F) :
    (∀ᶠ t in atTop, BddAbove {n | RamseyWitness r F t n}) ∧
      (fun t : ℕ => Real.logb 2 (ramseyR r F t)) =o[atTop] (fun t : ℕ => (t : ℝ) ^ (r - 1)) :=
  theoremC_littleO_of cor2_proved lemma61_proved r f hr F hF

theorem hb_le_final (η : ℝ) (h0 : 0 < η) (h1 : η ≤ 1) :
    hb η ≤ η * Real.logb 2 (Real.exp 1 / η) := hb_le' η h0 h1

theorem theorem1_final : type_of% @theorem1 := @theorem1_of lemma22
theorem corollary2_final : type_of% @corollary2 := @corollary2_of lemma22
theorem corollary3_final : type_of% @corollary3 := @corollary3_of lemma22
theorem lemma61_final : type_of% @lemma61 := @lemma61'
theorem lemma61_count_final : type_of% @lemma61_count := @lemma61_count'

/-! Exact-type checks against `Statements.lean` (elaboration fails if any type differs). -/
example : type_of% @theoremD := @theoremD_final
example : type_of% @theoremD_ramsey := @theoremD_ramsey_final
example : type_of% @theoremD_ramseyR := @theoremD_ramseyR_final
example : type_of% @theoremC := @theoremC_final
example : type_of% @theoremC_littleO := @theoremC_littleO_final
example : type_of% @hb_le := @hb_le_final
end P1
#print axioms P1.theoremD_final
#print axioms P1.theoremD_ramsey_final
#print axioms P1.theoremD_ramseyR_final
#print axioms P1.theoremC_final
#print axioms P1.theoremC_littleO_final
#print axioms P1.hb_le_final
#print axioms P1.theorem1_final
#print axioms P1.corollary2_final
#print axioms P1.corollary3_final
#print axioms P1.lemma61_final
#print axioms P1.lemma61_count_final
