# P1Lean: Lean 4 formalization of the paper

*An entropy-defect blow-up lemma for hypergraphs and a question of Amir, Shapira and Tyomkyn* (`../paper/`). The formalization was written from a development draft of the paper; result names (Theorem 1, Corollaries 2–3, Lemma 6.1, Theorems C and D, Corollary D′) agree with the paper.

Build: `lake build` (Lean v4.37.0-rc1, Mathlib 31ce06e). The build succeeds with no `sorry` anywhere in the library
(0 `declaration uses 'sorry'` warnings). The remaining warnings are Mathlib's "consider adding `module`" import
notices and pre-existing linter/deprecation warnings in `Lemma61.lean`. The build also prints the
`#print axioms` lines of `Final.lean`, `AST.lean`, `FinalV2.lean` and `BridgeV2.lean`, all of them
`[propext, Classical.choice, Quot.sound]`.

Check: `lake env lean P1Lean/Final.lean` prints 11 lines, the `#print axioms` output for every `*_final` theorem.
`lake env lean P1Lean/AST.lean` prints 23 lines, the `#print axioms` output for the top-level AST theorems, the
`ASTA_*`/`ASTB_*` theorems and the bridge lemmas. `lake env lean P1Lean/FinalV2.lean` prints 6 lines (the
`*_final` theorems of part (D-v2) and Corollary D′) and `lake env lean P1Lean/BridgeV2.lean` prints 8. Every line
reads `[propext, Classical.choice, Quot.sound]`, so there is no `sorryAx`.

## How statements and proofs correspond

- `Statements.lean` contains no theorems. Each main result of the paper is a `Prop`-valued **specification**
  in namespace `P1.Spec` (for example `def P1.Spec.theorem1 : Prop := ∀ {α : Type u} ..., PartiteContainsK V G t`),
  with the binders, hypotheses and conclusion written exactly as in the paper's statement.
- `Final.lean` proves each specification by a theorem whose **declared type is the specification constant**
  (`theorem theorem1_final : Spec.theorem1 := ...`). The kernel therefore checks the correspondence, and an
  auditor only needs to compare the paper with `Statements.lean` and `Defs.lean`.

| specification (`Statements.lean`) | theorem (`Final.lean`) |
|---|---|
| `P1.Spec.hb_le` | `P1.hb_le_final` |
| `P1.Spec.theorem1` | `P1.theorem1_final` |
| `P1.Spec.corollary2` | `P1.corollary2_final` |
| `P1.Spec.corollary3` | `P1.corollary3_final` |
| `P1.Spec.lemma61` | `P1.lemma61_final` |
| `P1.Spec.lemma61_count` | `P1.lemma61_count_final` |
| `P1.Spec.theoremD` | `P1.theoremD_final` |
| `P1.Spec.theoremD_ramsey` | `P1.theoremD_ramsey_final` |
| `P1.Spec.theoremD_ramseyR` | `P1.theoremD_ramseyR_final` |
| `P1.Spec.theoremC` | `P1.theoremC_final` |
| `P1.Spec.theoremC_littleO` | `P1.theoremC_littleO_final` |

Theorem D, part (D-v2), and Corollary D′ follow the same pattern, in `StatementsV2.lean` and `FinalV2.lean`:

| specification (`StatementsV2.lean`) | theorem (`FinalV2.lean`) | paper |
|---|---|---|
| `P1.Spec.theoremDv2` | `P1.theoremDv2_final` | Theorem D, part (D-v2), main part |
| `P1.Spec.theoremDv2_ramsey` | `P1.theoremDv2_ramsey_final` | (D-v2), bound over witnesses |
| `P1.Spec.theoremDv2_ramseyR` | `P1.theoremDv2_ramseyR_final` | (D-v2), via `ramseyR`, with finiteness |
| `P1.Spec.theoremDv2_power` | `P1.theoremDv2_power_final` | Corollary D′ with the exact threshold t₀(F,c) |
| `P1.Spec.theoremDv2_power_nat` | `P1.theoremDv2_power_nat_final` | Corollary D′ with the larger integer threshold max(⌈2^{x₀}⌉, 2^{M+1}) |
| `P1.Spec.theoremDv2_power_ramseyR` | `P1.theoremDv2_power_ramseyR_final` | Corollary D′, `∃ t₀` form |

## Files

- `Defs.lean`: definitions and sanity `example`s. `STATEMENTS.md` maps each Lean statement to the paper.
- `Statements.lean`: the specifications `P1.Spec.*` and the constants `expB`, `saveC` of Theorem D.
- `Entropy*`: discrete Shannon entropy library (bits).
- `Pattern/Lemma22.lean`: Mubayi's pattern inequality (Lemma 2.2).
- `Theorem1.lean`: Prop 2.3, Lemma 3.1 (entropy split), extraction, Theorem 1, Corollaries 2–3, (1.1).
- `Lemma61.lean`: the embedding lemma, with existence and count.
- `TheoremD.lean`: Theorems D and C from Corollary 2 and Lemma 6.1, which enter as the hypotheses `Cor2Stmt` and
  `Lemma61Stmt`. `Final.lean` checks by `rfl` that these are `Spec.corollary2.{0}` and `Spec.lemma61.{0}`.
- `Final.lean`: assembly, the 11 `*_final` theorems.
- `StatementsV2.lean`: the specifications of Theorem D, part (D-v2), and Corollary D′, and the threshold exponent
  `thrXv2` (x₀ of Corollary D′).
- `TheoremDv2.lean`: part (D-v2) and Corollary D′ from Corollary 2 and Lemma 6.1, through the same `core` lemma as
  part (D-v1) in `TheoremD.lean`, with ρ = (t·log₂ t)^{−1/(M+1)}; also `admissible_mono`.
- `FinalV2.lean`: assembly, the 6 `*_final` theorems of part (D-v2) and Corollary D′.
- `IndependentV2/Statement.lean`: a second, Mathlib-only statement of part (D-v2) (namespace `ASTv2Indep`).
- `BridgeV2.lean`: the equivalence of that statement with `P1.Spec.theoremDv2_ramsey` (`indep_iff_spec`,
  `indepR_iff_specR`), the self-contained forms `amir_shapira_tyomkyn_explicit_v2` and
  `amir_shapira_tyomkyn_quantitative_v2`, and `saveC_lt_v2_range` (the saving c of (D-v1) is below 1/(M+1)).
- `Supplementary/TheoremBStatement.lean`: **NOT PROVED, statement only.** The supplementary Theorem B and the
  admissibility of β(k,K), as the `Prop`-valued definitions `P1.Unproved.theoremB` and `P1.Unproved.betaB_spec`,
  together with the definition `betaB`. The file is compiled, so the statements are type-checked. It contains no
  theorem, and nothing else imports it.

Fully proved: Theorem 1, Corollaries 2 and 3, Lemma 6.1 (both forms), Theorem D part (D-v1) (all three forms),
Theorem D part (D-v2) (all three forms), Corollary D′ (three forms), Theorem C (both forms) and (1.1).
Not formalized: Proposition 7.3 of the paper (the limit of the parameter optimisation) and the variant constant
in Remark 7.2; both are proved on paper only.
NOT proved: Theorem B and the admissibility of β(k,K) (k-uniform Rödl–Schacht Theorem 4). They appear only as
statements in `Supplementary/TheoremBStatement.lean`. Theorems C and D do not depend on them.

## Top-level statements and the independent fidelity audit
- `P1Lean/AST.lean` contains `amir_shapira_tyomkyn_question` and `amir_shapira_tyomkyn_quantitative`. Both are stated using only Lean core and Mathlib, with no project definitions in the statement, and both are fully proved.
- `P1Lean/Independent/A.lean` and `P1Lean/Independent/B.lean` are two independent formalizations of the question, each written from the paper alone. They are copied verbatim, with only the namespace changed. Both are proved as `ASTA_question` and `ASTB_question`.
- `P1Lean/AST_AUDIT.md` compares the formalizations side by side and lists the equivalence lemmas.
- For part (D-v2), `P1Lean/BridgeV2.lean` contains `amir_shapira_tyomkyn_explicit_v2` and `amir_shapira_tyomkyn_quantitative_v2`, also stated using only Lean core and Mathlib, and proves the Mathlib-only statement `ASTv2Indep.TheoremDv2` of `IndependentV2/Statement.lean` equivalent to the project's specification.
