# An entropy-defect blow-up lemma for hypergraphs and a question of Amir, Shapira and Tyomkyn

**Author:** Michael Amor Righi (michael@righi.me). Preprint, 2 December 2026. **Not peer reviewed.**

## Result
- **Main new contribution: Theorem 1, an entropy-defect blow-up lemma.** It is a defect-sensitive refinement of Mubayi's pattern inequality for k-partite k-graphs.
- **Application: an answer to a question of Amir, Shapira and Tyomkyn** (arXiv:1805.07781, §1.2). For every r ≥ 4 and every r-graph F,

  R_{r,F}(t) ≤ 2^{o(t^{r−1})},

  and quantitatively log₂ R_{r,F}(t) < (t+1)^{r−1−c} with c = (r−1)/(4·C(|V(F)|,r)·(r−1)+1) > 0.

**Scope.** This is an Erdős–Hajnal-type question about r-uniform hypergraphs with r ≥ 4. It is **not** the classical Erdős–Hajnal conjecture for graphs, which remains open. The Conlon–Fox–Sudakov conjecture R_{r,F}(t) ≤ 2^{t^{r−2+o(1)}} also remains open.

## Contents
| Path | What |
|---|---|
| `paper/` | Manuscript (LaTeX source, `main.pdf`, `refs.bib`) |
| `lean/` | Complete Lean 4 formalization; see `lean/README.md` |
| `lean/P1Lean/STATEMENTS.md` | How the formal definitions and statements correspond to the paper |
| `lean/P1Lean/AST_AUDIT.md` | Independent statement-fidelity audit against the original question |
| `docs/independent/` | Reading notes from the two independent formalizations of the question |
| `docs/NOVELTY.md` | Concise literature and novelty audit |
| `verification/` | Closure audit, independent kernel re-check (nanoda), clean-build script and evidence |
| `AI-DISCLOSURE.md` | How AI systems were used |

## Verification status
- **Machine-checked in Lean 4** (v4.37.0-rc1, Mathlib `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`):
  - Theorem 1 and Corollaries 2–3;
  - the embedding lemma (Lemma 6.1);
  - Theorems C and D;
  - the self-contained statements `amir_shapira_tyomkyn_question` and `amir_shapira_tyomkyn_quantitative`.
- **Axioms:** only `propext`, `Classical.choice` and `Quot.sound`. No `sorry` and no `native_decide` appear in any closure.
- **Independent kernel:** nanoda 0.4.31 re-checked 31,344 declarations with no errors.
- **Not formally verified:** Theorem B (a k-uniform Rödl–Schacht theorem, in the appendix). Theorems C and D do not use it.
- **No human expert has yet reviewed the mathematics.** Lean certifies correctness relative to the formal statements; their fidelity is documented in `STATEMENTS.md` and `AST_AUDIT.md`.

## Build and check
```bash
cd lean
lake exe cache get      # Mathlib build cache
lake build              # ~18k jobs; only this project's modules compile
lake env lean P1Lean/AST.lean    # prints nothing on success
```
To check the axioms, run `#print axioms amir_shapira_tyomkyn_question` in a file that imports `P1Lean.AST`. For a clean-room rebuild with the export and the nanoda re-check, see `verification/REPRODUCE.md`. Expect 13 `declaration uses 'sorry'` warnings, all from `lean/P1Lean/Statements.lean`. They come from statement stubs whose proved versions are in `Final.lean`; the closure audit confirms the main theorems never reach them.

## License
Code: Apache-2.0. Manuscript and documentation: CC BY 4.0. See `LICENSE.md`.
