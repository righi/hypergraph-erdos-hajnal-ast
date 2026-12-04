import P1Lean.StatementsV2
import P1Lean.TheoremDv2
import P1Lean.Final

/-! # v2 candidate: final assembly of Theorem D′ and Corollary (a)

As in `Final.lean` (unchanged), each `*_final` theorem has as its **declared type** the
specification constant `P1.Spec.*` of `StatementsV2.lean`. Corollary 2 and Lemma 6.1 are
discharged by v1's `cor2_proved` and `lemma61_proved` (from `Final.lean`).

| specification (`StatementsV2.lean`) | proved by |
|---|---|
| `Spec.theoremDv2` | `theoremDv2_final` |
| `Spec.theoremDv2_ramsey` | `theoremDv2_ramsey_final` |
| `Spec.theoremDv2_ramseyR` | `theoremDv2_ramseyR_final` |
| `Spec.theoremDv2_power` | `theoremDv2_power_final` |
| `Spec.theoremDv2_power_nat` | `theoremDv2_power_nat_final` |
| `Spec.theoremDv2_power_ramseyR` | `theoremDv2_power_ramseyR_final` |
-/
namespace P1

theorem theoremDv2_final : Spec.theoremDv2 :=
  fun r f hr hf F hF t ht hadm n hn H hH hHF =>
    theoremDv2_of cor2_proved lemma61_proved r f hr hf F hF t ht hadm n hn H hH hHF

theorem theoremDv2_ramsey_final : Spec.theoremDv2_ramsey :=
  fun r f hr hf F hF t ht hadm n hw =>
    theoremDv2_ramsey_of cor2_proved lemma61_proved r f hr hf F hF t ht hadm n hw

theorem theoremDv2_ramseyR_final : Spec.theoremDv2_ramseyR :=
  fun r f hr hf F hF t ht hadm =>
    theoremDv2_ramseyR_of cor2_proved lemma61_proved r f hr hf F hF t ht hadm

theorem theoremDv2_power_final : Spec.theoremDv2_power :=
  fun r f hr hf F hF c hc t ht hadm hx n hw =>
    theoremDv2_power_of cor2_proved lemma61_proved r f hr hf F hF c hc t ht hadm hx n hw

theorem theoremDv2_power_nat_final : Spec.theoremDv2_power_nat :=
  fun r f hr hf F hF c hc t ht n hw =>
    theoremDv2_power_nat_of cor2_proved lemma61_proved r f hr hf F hF c hc t ht n hw

theorem theoremDv2_power_ramseyR_final : Spec.theoremDv2_power_ramseyR :=
  fun r f hr hf F hF c hc =>
    theoremDv2_power_ramseyR_of cor2_proved lemma61_proved r f hr hf F hF c hc

end P1
#print axioms P1.theoremDv2_final
#print axioms P1.theoremDv2_ramsey_final
#print axioms P1.theoremDv2_ramseyR_final
#print axioms P1.theoremDv2_power_final
#print axioms P1.theoremDv2_power_nat_final
#print axioms P1.theoremDv2_power_ramseyR_final
