# An entropy-defect blow-up lemma for hypergraphs and a question of Amir, Shapira and Tyomkyn

**Author:** Michael Amor Righi (michael@righi.me, ORCID [0009-0006-3170-9540](https://orcid.org/0009-0006-3170-9540)). Preprint, version `preprint-v2`, 4 December 2026. **Not peer reviewed.**

**Cite as:** Michael Amor Righi, *An entropy-defect blow-up lemma for hypergraphs and a question of Amir, Shapira and Tyomkyn*, preprint, version preprint-v2 (4 December 2026), doi:[10.5281/zenodo.24770062](https://doi.org/10.5281/zenodo.24770062).

**Quick links:**
- [Main paper (PDF)](paper/entropy-defect-blowup-AST.pdf)
- [Supplementary note (PDF)](paper/supplement-theorem-B.pdf)
- [Verification instructions](verification/REPRODUCE.md)
- [Verification record](verification/VERIFICATION.md)
- [AI disclosure](AI-DISCLOSURE.md)
- [Novelty audit](docs/NOVELTY.md)

## Result
- **Main new contribution: Theorem 1, an entropy-defect blow-up lemma.** It is a defect-sensitive refinement of Mubayi's pattern inequality for k-partite k-graphs.
- **Application: an answer to a question of Amir, Shapira and Tyomkyn** (arXiv:1805.07781, §1.2). For every r ≥ 4 and every r-graph F,

  R_{r,F}(t) ≤ 2^{o(t^{r−1})}.

- **Quantitative forms (Theorem D and Corollary D′).** With f = |V(F)| and M = C(f,r):
  - (D-v1): log₂ R_{r,F}(t) < (t+1)^{r−1−c} for t ≥ t₀(F), with c = (r−1)/(4M(r−1)+1) > 0;
  - (D-v2): log₂ R_{r,F}(t) < r·2^{r+5}(2f)^f · t^{r−1−1/(M+1)} (log₂ t)^{M/(M+1)} for every integer t ≥ 2 with t·log₂ t ≥ 2^{M+1};
  - Corollary D′: every power saving c < 1/(M+1) is achieved, from an explicit t₀(F,c).

  (D-v2) is a re-optimisation of the parameters in the proof of (D-v1); it uses no new lemma. It is asymptotically stronger, but numerically weaker than (D-v1) below a very large crossover value of t (Section 8 of the paper).

**Scope.** This is an Erdős–Hajnal-type question about r-uniform hypergraphs with r ≥ 4. It is **not** the classical Erdős–Hajnal conjecture for graphs, which remains open. The Conlon–Fox–Sudakov conjecture R_{r,F}(t) ≤ 2^{t^{r−2+o(1)}} also remains open.

## Contents
| Path | What |
|---|---|
| `paper/entropy-defect-blowup-AST.tex`, `.pdf` | Manuscript (LaTeX source and PDF); bibliography `paper/refs.bib`; build with `make -C paper` |
| `paper/supplement-theorem-B.tex`, `.pdf` | Supplementary note on Theorem B (not formally verified) |
| `computations/` | Python scripts (standard library only) that regenerate every numerical table and computational claim of the paper; see `computations/README.md` |
| `lean/` | Complete Lean 4 formalization (Lake project, library `P1Lean`); see `lean/README.md` |
| `lean/P1Lean/Statements.lean`, `StatementsV2.lean` | The paper's main results as `Prop`-valued specifications `P1.Spec.*`; `lean/P1Lean/Final.lean` and `FinalV2.lean` prove each one |
| `lean/P1Lean/STATEMENTS.md` | How the formal definitions and statements correspond to the paper |
| `lean/P1Lean/AST_AUDIT.md` | Independent statement-fidelity audit against the original question |
| `lean/P1Lean/Supplementary/TheoremBStatement.lean` | Statement of Theorem B only (**not proved**; no theorem asserts it) |
| `docs/independent/` | Reading notes from the two independent formalizations of the question |
| `docs/NOVELTY.md` | Concise literature and novelty audit |
| `verification/` | Clean-room script, closure audit, independent kernel re-check (nanoda), negative controls, evidence of recorded runs (`VERIFICATION.md`, `REPRODUCE.md`) |
| `AI-DISCLOSURE.md` | How AI systems were used |

## Verification status
- **Machine-checked in Lean 4** (v4.37.0-rc1, Mathlib `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`):
  - Theorem 1 and Corollaries 2–3;
  - the embedding lemma (Lemma 6.1);
  - Theorem C, and Theorem D in both parts (D-v1) and (D-v2);
  - Corollary D′;
  - the self-contained statements `amir_shapira_tyomkyn_question`, `amir_shapira_tyomkyn_quantitative`, `amir_shapira_tyomkyn_explicit_v2` and `amir_shapira_tyomkyn_quantitative_v2`, whose statements use only Lean core and Mathlib.
- **Statements are kernel-linked to their specifications:** each `P1.X_final` theorem has as its declared type the `Prop`-valued specification `P1.Spec.X` of `Statements.lean` or `StatementsV2.lean`; the closure audit checks this.
- **Axioms:** only `propext`, `Classical.choice` and `Quot.sound`. The library contains no `sorry`, no `admit`, no `axiom` declaration and no `native_decide`; `lake build` prints no `declaration uses 'sorry'` warning.
- **Independent kernel:** nanoda 0.4.31 re-checks the exported closure of the 29 main declarations, Mathlib included, with unpermitted axioms treated as a hard error. Negative controls (a scratch module with an axiom and a `sorry`) confirm that the build check, source scan, closure audit and nanoda each reject them. Recorded runs and results: `verification/VERIFICATION.md`.
- **Proved on paper only, not formalized:** Proposition 7.3 (the limit of the parameter optimisation behind (D-v2), for this proof route only) and the variant constant in Remark 7.2.
- **Not formally verified:** Theorem B (a k-uniform Rödl–Schacht theorem, in the supplementary note). It appears in Lean only as a statement (`P1.Unproved.theoremB`). Theorems C and D do not use it.
- **No human expert has yet reviewed the mathematics.** Lean certifies correctness relative to the formal statements; their fidelity is documented in `STATEMENTS.md` and `AST_AUDIT.md`.

## Build and check
```bash
cd lean
lake exe cache get                   # Mathlib build cache
lake build                           # ~18k jobs; only this project's 22 modules compile; no sorry warnings
lake env lean P1Lean/AST.lean        # 23 lines "... depends on axioms: [propext, Classical.choice, Quot.sound]"
lake env lean P1Lean/BridgeV2.lean   # 8 such lines
```
`lake env lean P1Lean/Final.lean` and `lake env lean P1Lean/FinalV2.lean` print the same axiom line for each of the 11 and 6 `P1.*_final` theorems, and `lake env lean ../verification/Audit.lean` (from `lean/`) runs the full closure audit of the 29 main declarations. For the clean-room rebuild with the source scan, export, nanoda re-check and negative controls, see `verification/REPRODUCE.md`. The paper builds with `make -C paper`, and the computations run with `make -C paper computations`.

## License
Code: Apache-2.0. Manuscript and documentation: CC BY 4.0. See `LICENSE.md`.
