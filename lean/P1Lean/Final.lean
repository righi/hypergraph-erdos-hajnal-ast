import P1Lean.Statements
import P1Lean.TheoremD
import P1Lean.Theorem1
import P1Lean.Lemma61
import P1Lean.Pattern.Lemma22

/-! # Final assembly: the main results of proof-v3 with all hypotheses discharged.

Each `*_final` theorem below has as its **declared type** the corresponding specification
constant `P1.Spec.*` of `Statements.lean` (a `Prop`-valued definition stating the paper's result),
so the statement-to-proof correspondence is enforced by the kernel: an auditor compares the paper
with `Statements.lean` only. The proofs use only the files `Theorem1.lean`, `Lemma61.lean`,
`TheoremD.lean` and `Pattern/Lemma22.lean`. `#print axioms` at the end shows no `sorryAx`.

| specification (`Statements.lean`) | proved by |
|---|---|
| `Spec.hb_le` | `hb_le_final` |
| `Spec.theorem1` | `theorem1_final` |
| `Spec.corollary2` | `corollary2_final` |
| `Spec.corollary3` | `corollary3_final` |
| `Spec.lemma61` | `lemma61_final` |
| `Spec.lemma61_count` | `lemma61_count_final` |
| `Spec.theoremD` | `theoremD_final` |
| `Spec.theoremD_ramsey` | `theoremD_ramsey_final` |
| `Spec.theoremD_ramseyR` | `theoremD_ramseyR_final` |
| `Spec.theoremC` | `theoremC_final` |
| `Spec.theoremC_littleO` | `theoremC_littleO_final` |

The supplementary Theorem B is not proved and has no `*_final` theorem; its statement is in
`Supplementary/TheoremBStatement.lean`. -/
namespace P1
open Filter Asymptotics

/-- The interface statements of `TheoremD.lean` are the `Type`-instances of the specifications. -/
example : Cor2Stmt = Spec.corollary2.{0} := rfl
example : Lemma61Stmt = Spec.lemma61.{0} := rfl

theorem cor2_proved : Cor2Stmt := fun {_} _ k N t hk V hV hN P hP G hGS σ η hσ0 hσ hη hη2 hNk ht2 htN hyp =>
  corollary2_of lemma22 k N t hk V hV hN P hP G hGS σ η hσ0 hσ hη hη2 hNk ht2 htN hyp
theorem lemma61_proved : Lemma61Stmt := fun k f hk hf F hF ρ hρ0 hρ {_} _ _ H hH hn hdH hdHc =>
  lemma61' k f hk hf F hF ρ hρ0 hρ H hH hn hdH hdHc

theorem hb_le_final : Spec.hb_le := hb_le'

theorem theorem1_final.{u} : Spec.theorem1.{u} := @theorem1_of lemma22
theorem corollary2_final.{u} : Spec.corollary2.{u} := @corollary2_of lemma22
theorem corollary3_final.{u} : Spec.corollary3.{u} := @corollary3_of lemma22
theorem lemma61_final.{u} : Spec.lemma61.{u} := @lemma61'
theorem lemma61_count_final.{u} : Spec.lemma61_count.{u} := @lemma61_count'

theorem theoremD_final : Spec.theoremD :=
  theoremD_of cor2_proved lemma61_proved

theorem theoremD_ramsey_final : Spec.theoremD_ramsey :=
  theoremD_ramsey_of cor2_proved lemma61_proved

theorem theoremD_ramseyR_final : Spec.theoremD_ramseyR :=
  theoremD_ramseyR_of cor2_proved lemma61_proved

theorem theoremC_final : Spec.theoremC :=
  theoremC_of cor2_proved lemma61_proved

theorem theoremC_littleO_final : Spec.theoremC_littleO :=
  theoremC_littleO_of cor2_proved lemma61_proved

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
