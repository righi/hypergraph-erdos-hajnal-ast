# P1Lean: Lean 4 formalization of attempts/P1/proof-v3.md

Build: `lake build` (Lean v4.37.0-rc1, Mathlib 31ce06e). The build succeeds with no `sorry` anywhere in the library
(0 `declaration uses 'sorry'` warnings). The remaining warnings are Mathlib's "consider adding `module`" import
notices and pre-existing linter/deprecation warnings in `Lemma61.lean`. The build also prints the
`#print axioms` lines of `Final.lean` and `AST.lean`, all of them `[propext, Classical.choice, Quot.sound]`.

Check: `lake env lean P1Lean/Final.lean` prints 11 lines, the `#print axioms` output for every `*_final` theorem.
`lake env lean P1Lean/AST.lean` prints 23 lines, the `#print axioms` output for the top-level AST theorems, the
`ASTA_*`/`ASTB_*` theorems and the bridge lemmas. Every line reads `[propext, Classical.choice, Quot.sound]`, so
there is no `sorryAx`.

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
- `Supplementary/TheoremBStatement.lean`: **NOT PROVED, statement only.** The supplementary Theorem B and the
  admissibility of β(k,K), as the `Prop`-valued definitions `P1.Unproved.theoremB` and `P1.Unproved.betaB_spec`,
  together with the definition `betaB`. The file is compiled, so the statements are type-checked. It contains no
  theorem, and nothing else imports it.

Fully proved: Theorem 1, Corollaries 2 and 3, Lemma 6.1 (both forms), Theorem D (all three forms), Theorem C
(both forms) and (1.1).
NOT proved: Theorem B and the admissibility of β(k,K) (k-uniform Rödl–Schacht Theorem 4). They appear only as
statements in `Supplementary/TheoremBStatement.lean`. Theorems C and D do not depend on them.

## Top-level statements and the independent fidelity audit
- `P1Lean/AST.lean` contains `amir_shapira_tyomkyn_question` and `amir_shapira_tyomkyn_quantitative`. Both are stated using only Lean core and Mathlib, with no project definitions in the statement, and both are fully proved.
- `P1Lean/Independent/A.lean` and `P1Lean/Independent/B.lean` are two independent formalizations of the question, each written from the paper alone. They are copied verbatim, with only the namespace changed. Both are proved as `ASTA_question` and `ASTB_question`.
- `P1Lean/AST_AUDIT.md` compares the formalizations side by side and lists the equivalence lemmas.
