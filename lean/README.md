# P1Lean: Lean 4 formalization of attempts/P1/proof-v3.md

Build: `lake build` (Lean v4.37.0-rc1, Mathlib 31ce06e).
Check: `lake env lean P1Lean/Final.lean` prints `#print axioms` for every main result. Each depends only on
`[propext, Classical.choice, Quot.sound]`, so there is no `sorryAx`.

- `Defs.lean`: definitions (no sorry). `STATEMENTS.md` maps each Lean statement to the paper.
- `Statements.lean`: the target statements. Their proofs are intentionally `sorry` here; `Final.lean` proves
  each one with a type checked to be identical (`example : type_of% @X := @X_final`).
- `Entropy*`: discrete Shannon entropy library (bits).
- `Pattern/Lemma22.lean`: Mubayi's pattern inequality (Lemma 2.2).
- `Theorem1.lean`: Prop 2.3, Lemma 3.1 (entropy split), extraction, Theorem 1, Corollaries 2–3, (1.1).
- `Lemma61.lean`: the embedding lemma, with existence and count.
- `TheoremD.lean`: Theorems D and C from Corollary 2 and Lemma 6.1.
- `Final.lean`: assembly.

Fully proved: Theorem 1, Corollaries 2 and 3, Lemma 6.1 (both forms), Theorem D (all three forms), Theorem C
(both forms) and (1.1).
NOT proved: `theoremB` and `betaB_spec` (k-uniform Rödl–Schacht Theorem 4). Theorems C and D do not depend on them.

## Top-level statements and the independent fidelity audit
- `P1Lean/AST.lean` contains `amir_shapira_tyomkyn_question` and `amir_shapira_tyomkyn_quantitative`. Both are stated using only Lean core and Mathlib, with no project definitions in the statement, and both are fully proved.
- `P1Lean/Independent/A.lean` and `P1Lean/Independent/B.lean` are two independent formalizations of the question, each written from the paper alone. They are copied verbatim, with only the namespace changed. Both are proved as `ASTA_question` and `ASTB_question`.
- `P1Lean/AST_AUDIT.md` compares the formalizations side by side and lists the equivalence lemmas.
