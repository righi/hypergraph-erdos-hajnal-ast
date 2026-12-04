# Statement-fidelity audit: the Amir–Shapira–Tyomkyn question

Paper: M. Amir, A. Shapira, M. Tyomkyn, *Two Erdős–Hajnal-type theorems in hypergraphs*,
arXiv:1805.07781v1, end of §1.2.

Three formalizations are compared:

- **Ours (P1)**: `P1Lean/Defs.lean` (`RamseyWitness`, `ramseyR`) and `P1.theoremC_final` /
  `P1.theoremD_ramsey_final` (`Final.lean`).
- **A**: written independently from the paper alone. Copied to `P1Lean/Independent/A.lean`, namespace `ASTA`.
- **B**: written independently from the paper alone. Copied to `P1Lean/Independent/B.lean`, namespace `ASTB`.

Neither A nor B saw `P1Lean`. The bridge and all proofs are in `P1Lean/AST.lean`.

## 1. Provenance of the imported files

| File | sha256 |
|---|---|
| `independent-A/AST/Question.lean` (original) | `3b2e3f9b4edfa5cc75d3866641fbc314fd33e4d233a421706f2e822cfd59b55b` |
| `independent-B/AST/Question.lean` (original) | `a7351ad40527633c8dcda237830a15666915561f66bccaee8c0c6bed216d70af` |
| `independent-A/AST/READING.md` | `3e4983f2e0e1c9ded570e8753710763f6b3c44726680189ab1668a86e06f6ac8` |
| `independent-B/AST/READING.md` | `6eed2a5446df632387a2c23f78f58f61c5e163c2138961d646bd619e5b42f75a` |
| `P1Lean/Independent/A.lean` (copy) | `280db3cdab08fb2159ee417ab1e9e97a6109a9dde9762afc2a584838e69577d8` |
| `P1Lean/Independent/B.lean` (copy) | `bd523b4fcdbd97b6077fa15705c3a1c8799842bc725e0aad69936385a12c2042` |

The copies were made with `sed` rewriting only the lines `namespace AST` and `end AST`. The full
`diff original copy` output:

```
A:
15c15
< namespace AST
---
> namespace ASTA
194c194
< end AST
---
> end ASTA

B:
16c16
< namespace AST
---
> namespace ASTB
330c330
< end AST
---
> end ASTB
```

No other identifier contains `AST` as a namespace. Names such as `ASTQuestion` are unchanged, and so are the doc
references to `AST/READING.md`. Both originals use the same toolchain (`v4.37.0-rc1`) and `import Mathlib`.

## 2. Key quotes from the paper (as recorded in A's and B's READING.md)

- **Definition** (§1.2): "Letting K^{(r)}_{t,...,t} denote the complete r-partite r-graph with parts
  of size t, we define R_{r,F}(t) to be the size of the largest induced F-free r-graph G, so that
  neither G nor Ḡ contain a copy of K^{(r)}_{t,...,t}."
- **r = 3 analogue** (§1.2): "... asking if for every fixed F we have R_{3,F}(t) ≤ 2^{o(t^2)}, and the
  results of [6, 16] establish that this is indeed the case."
- **The question** (end of §1.2): "The most natural question is if one can extend the results of
  [6, 16] by showing that R_{r,F}(t) ≤ 2^{o(t^{r−1})} for every r ≥ 4 (the case r = 3 was handled in
  [6, 16]). We should mention that [6] conjectured that in fact R_{r,F}(t) ≤ 2^{t^{r−2+o(1)}}."
- **Bound (1)**: "It follows from [7] ... that R_{r,F}(t) ≤ 2^{O(t^{r−1})}."
- **Abstract**: "... neither G nor its complement contain a complete r-partite *subgraph* with parts
  of size t." This means non-induced containment of K.
- **§4 usage**: "Let G to be an (r − 1)-graph on n vertices which is induced F-free and such that G
  and Ḡ do not contain a K^{(r−1)}_{c0 t,...,c0 t}"; "G+ contains a copy of K^{(r)}_{t,...,t} on
  vertex classes Q1, ..., Qr"; "the r-graph G+ has N = n^{c1 t} vertices ... Therefore,
  R_{r,F+}(t) ≥ N". So "size" means the number of vertices, and containment is a subgraph on disjoint
  classes.
- **Conventions** (§1.3): "log denotes the natural logarithm"; "ignoring rounding issues".
- **Footnote 3**: for r = 3, "R_{3,F}(t) ≤ 2^{t^{2−c}} where c = c(F) ... goes to zero with |V(F)|".
  So t₀ and c may depend on F.

## 3. Side-by-side comparison

| Aspect | Ours (P1) | A (`ASTA`) | B (`ASTB`) |
|---|---|---|---|
| Hypergraph type | `Finset (Finset (Fin n))` plus the separate predicate `IsUniform r` | `UHypergraph r V`: `edges : Set (Finset V)` with proof `card_edge` | Same structure as A (`card_eq`) |
| Host vertex set | `Fin n` | `Fin n` | `Fin n` |
| **Which F** | any `F : Finset (Finset (Fin f))`, any `f`. Theorem C assumes `IsUniform r F`, but the f < r and f = 0 cases are included. A non-uniform F is allowed by the definition, and only its r-sets matter (`ramseyWitness_filter`) | every `F : UHypergraph r (Fin k)`, every k ≥ 0 (uniform by type) | same as A |
| Degenerate F | k < r means no edges: F embeds induced into every G with ≥ k vertices, so witnesses are small. k = 0 means no witnesses. All are covered by Theorem C (no `f ≥ r` hypothesis) | the same, discussed in READING.md | the same; `R = 0` when no admissible G exists |
| **Induced condition** | `∃ φ : Fin f ↪ Fin n, ∀ e, e.card = r → (e ∈ F ↔ e.map φ ∈ H)` (over r-sets) | identical, over r-sets (`InducedContains`) | over **all** finsets e (`ContainsInduced`). Equivalent because F and G are r-uniform: both sides are false when e.card ≠ r (`inducedB_iff`) |
| Uniformity of G | `IsUniform r H` is part of `RamseyWitness` | by type | by type |
| Complement | `univ.powersetCard r \ H` | `{e \| e.card = r ∧ e ∉ G.edges}` | same as A |
| **Containment of K** | `ContainsK`: pairwise disjoint `U : Fin r → Finset`, each of card **exactly t**, with every transversal `univ.image u` (`u ∈ piFinset U`) an edge. Non-induced | an embedding `Fin r × Fin t ↪ Fin n` mapping every edge of `completePartite r t` (transversals `{(i, g i)}`) to an edge. Non-induced, parts of size exactly t implicitly | `ContainsKPartite`: disjoint `Q i`, card exactly t, every transversal an edge. Non-induced. Literally ours with the conjuncts reordered |
| **Ramsey function** | `RamseyWitness r F t n` (primary). `ramseyR := sSup` in ℕ, used only together with `BddAbove` | `IsWitness r F t n` (primary). `R := sSup` in ℕ, junk 0 if unbounded, used only with `RFinite` (`BddAbove`) | `Admissible F t G`; `RLe`/`RLeReal` predicates (primary). `R : ℕ∞ := ⨆`, which is ⊤ if unbounded |
| Finiteness handling | the bound is stated for all witnesses, so finiteness follows; `theoremC_littleO_final` asserts `BddAbove` explicitly | the same (`SubexpBound`); `SubexpBoundR` asserts `RFinite` | the ℕ∞ value cannot hide unboundedness; the main form uses `RLeReal` |
| **Log base** | `Real.logb 2 n ≤ δ·t^{r−1}` | `n ≤ 2^{ε t^{r−1}}` (rpow, base 2) | same as A |
| **Asymptotics** | ε–t₀: `∀ δ>0 ∃ t₀ ∀ t ≥ t₀ ∀ n witness`. Also `IsLittleO` + eventual `BddAbove` | ε–T. The R-form is proved equivalent (`subexpBound_iff_R`) | ε–t₀ (`ASTQuestion_r`). Proved equivalent to the ℕ∞ form (`ASTQuestion_r_iff_ENat`) and to `∃ g = o(t^{r−1}), ∀ᶠ t, R ≤ 2^{g t}` (`ASTQuestion_r_iff_littleO`) |
| `t^{r−1}` | ℕ exponent `r - 1` (Monoid.npow) | same | same |
| **Quantifier order** | ∀ r ≥ 2, ∀ f F (uniform), ∀ δ > 0, ∃ t₀, ∀ t ≥ t₀, ∀ n | ∀ r ≥ 4, ∀ k, ∀ F, ∀ ε > 0, ∃ T, ∀ t ≥ T, ∀ n | ∀ r ≥ 4, ∀ k, ∀ F, ∀ ε > 0, ∃ t₀, ∀ t ≥ t₀, ∀ G (on Fin n) |
| Range of r | Theorem C: r ≥ 2 | headline r ≥ 4; variants `ASTQuestion3`, `ASTQuestion2`; proves `¬ ASTQuestionFrom 1` | headline r ≥ 4; variant `ASTQuestion_all` (r ≥ 2) |
| **Power saving c** | Theorem D: `c = saveC r C(f,r) = (r−1)/(4·C(f,r)(r−1)+1)`, needs f ≥ r. Positivity is proved in the top-level theorem and in `saveC_pos_of_two_le` | not in scope (o(·) only) | not in scope |

All three agree that t₀ may depend on (r, F, ε), as footnote 3 requires (c(F) → 0). A notes
that a version uniform in F would be false.

## 4. Lean theorems proving each correspondence (`P1Lean/AST.lean`, namespace `P1.ASTBridge` unless rooted)

Conversions: `edgeFinset E` (Set to Finset, `mem_edgeFinset`, `edgeFinset_coe`), `toA S hS` and `toB S hS`
(uniform Finset to their structure).

| Correspondence | Theorem | Direction |
|---|---|---|
| ContainsK, explicit transversal form | `containsK_iff` | ↔ |
| A's K-embedding vs. our disjoint parts | `containsA_iff_containsK` | ↔ (no hypotheses on r or t) |
| A's complement vs. ours | `edgeFinset_complA` | equality |
| A's induced copy vs. ours | `inducedA_iff` | ↔ |
| **A's witness vs. ours** | `isWitnessA_iff` (A's F) and `ramseyWitness_iff_isWitnessA` (our uniform F) | ↔ both |
| A's `R` vs. `ramseyR` | `RA_eq_ramseyR` (literal equality, including the junk case); `RFiniteA_iff` | = and ↔ |
| B's K containment vs. ours | `containsKPartiteB_iff` | ↔ |
| B's complement | `edgeFinset_complB` | equality |
| B's all-finset induced vs. our r-set induced | `inducedB_iff` | ↔ (uses uniformity of F and G) |
| B's admissibility | `admissibleB_iff` | ↔ |
| **B's admissible-existence vs. ours** | `exists_admissibleB_iff` (B's F) and `ramseyWitness_iff_exists_admissibleB` (our uniform F) | ↔ both |
| B's `RLeReal` | `rLeRealB_iff` | ↔ |
| B's ℕ∞ `R` vs. `ramseyR` | `RB_eq_ramseyR` (under `BddAbove`); `RB_eq_top_iff` (`R = ⊤ ↔ ¬BddAbove`) | = and ↔ |
| A vs. B directly | `isWitnessA_iff_admissibleB` | ↔ |
| Non-uniform F | `ramseyWitness_filter` | ↔ |
| Theorem C as `n ≤ 2^{ε t^{r−1}}` | `witness_le_two_rpow` (from `P1.theoremC_final`) | implication |

Proved questions (root namespace):

- `ASTA_question : ASTA.ASTQuestion` (r ≥ 4), `ASTA_question3`, `ASTA_question2` (r ≥ 2),
  `ASTA_questionR : ASTA.ASTQuestionR`.
- `ASTB_question : ASTB.ASTQuestion` (r ≥ 4), `ASTB_question_all` (r ≥ 2),
  `ASTB_question_r (r) (hr : 2 ≤ r)`, `ASTB_question_r_ENat (r) (hr : 4 ≤ r)`,
  `ASTB_question_r_littleO (r) (hr : 4 ≤ r)` and their `_of_two_le` versions.
- `amir_shapira_tyomkyn_question` and `amir_shapira_tyomkyn_quantitative`. These are self-contained statements in plain Mathlib
  (`Finset (Finset (Fin n))`, `Fin f ↪ Fin n`, `Pairwise Disjoint`, `Finset.powersetCard`,
  `Real.logb`, `Real.rpow`). No P1, ASTA or ASTB definitions appear in their types.
- `saveC_pos_of_two_le : 0 < saveC r M` for r ≥ 2.

Only `P1.theoremC_final` and `P1.theoremD_ramsey_final` are used. Their declared types are the specifications
`P1.Spec.theoremC` and `P1.Spec.theoremD_ramsey` of `Statements.lean`, which contains only definitions (no
theorems, no `sorry`). The only other item used from `Statements.lean` is the definition `saveC`.
Every theorem listed prints `[propext, Classical.choice, Quot.sound]` under `#print axioms`.

## 5. Discrepancies found and their resolution

No substantive discrepancy was found. All three formalizations express the same mathematical
statement, and every bridging equivalence is proved in both directions. The only differences are in encoding:

1. **Junk value of R when unbounded.** Ours (`ramseyR`) and A's (`ASTA.R`) give `sSup = 0`, while B's ℕ∞ `R` gives
   `⊤`. This does not affect any primary statement, since all three primary forms quantify over witnesses. It is
   resolved by `RA_eq_ramseyR` (A and ours are literally equal), `RB_eq_ramseyR` (equal under
   `BddAbove`) and `RB_eq_top_iff` (B is `⊤` exactly when the witness set is unbounded, where ours is 0).
   Theorem C/D implies `BddAbove` for t ≥ t₀, so all three agree there.
2. **Induced condition over all finsets (B) vs. over r-sets (ours, A).** These are equivalent only because both F
   and G are r-uniform. `inducedB_iff` uses `F.card_eq` and `G.card_eq`. For a non-uniform "F" B's
   condition would be stronger, but B's type forbids that case.
3. **Uniformity of F.** Our definition accepts any `Finset (Finset (Fin f))`, while A and B force uniformity by type.
   - The direction ours → A/B (`ramseyWitness_iff_isWitnessA`, `ramseyWitness_iff_exists_admissibleB`) needs
     `IsUniform r F` to build A's or B's object. This direction does not hold literally for a non-uniform F,
     because no `UHypergraph r` has those edges.
   - `ramseyWitness_filter` shows such an F behaves exactly like its uniform part
     `F.filter (·.card = r)`, so no generality is lost.
4. **K via embedding (A) vs. disjoint parts (ours, B).** These are equivalent for all r and t, including r = 0 and
   t = 0 (`containsA_iff_containsK`, no side hypotheses). Both read containment as non-induced, with parts
   of size exactly t.
5. **Logarithm base.** The paper's `log` is natural (§1.3), but the bound is written as `2^{o(·)}`. All three use base
   2. The choice is immaterial for o(·), because ε rescales.
6. **Range of r.** We prove both A's and B's questions for every r ≥ 2, which strengthens the r ≥ 4 headline.
   r = 2 and r = 3 are known cases. A's `not_ASTQuestionFrom_one` shows r = 1 is false, so the
   statement has content.
7. **Positivity of c.** Our quantitative theorem states c explicitly as
   `(r−1)/(4·C(f,r)·(r−1)+1)` and proves `0 < c` for r ≥ 2, f ≥ r. A and B have no c (o(·) only).

## 6. The two top-level statements

```lean
theorem amir_shapira_tyomkyn_question :
    ∀ r : ℕ, 4 ≤ r →
    ∀ (f : ℕ) (F : Finset (Finset (Fin f))), (∀ e ∈ F, e.card = r) →
    ∀ ε : ℝ, 0 < ε →
    ∃ t₀ : ℕ, ∀ t : ℕ, t₀ ≤ t →
    ∀ (n : ℕ) (H : Finset (Finset (Fin n))),
      (∀ e ∈ H, e.card = r) →
      (¬ ∃ φ : Fin f ↪ Fin n, ∀ e : Finset (Fin f), e.card = r → (e ∈ F ↔ e.map φ ∈ H)) →
      (¬ ∃ U : Fin r → Finset (Fin n), (Pairwise fun i j => Disjoint (U i) (U j)) ∧
          (∀ i, (U i).card = t) ∧
          ∀ u : Fin r → Fin n, (∀ i, u i ∈ U i) → Finset.univ.image u ∈ H) →
      (¬ ∃ U : Fin r → Finset (Fin n), (Pairwise fun i j => Disjoint (U i) (U j)) ∧
          (∀ i, (U i).card = t) ∧
          ∀ u : Fin r → Fin n, (∀ i, u i ∈ U i) →
            Finset.univ.image u ∈ (Finset.univ : Finset (Fin n)).powersetCard r \ H) →
      (n : ℝ) ≤ (2 : ℝ) ^ (ε * (t : ℝ) ^ (r - 1))

theorem amir_shapira_tyomkyn_quantitative :
    ∀ r : ℕ, 2 ≤ r →
    ∀ (f : ℕ), r ≤ f → ∀ F : Finset (Finset (Fin f)), (∀ e ∈ F, e.card = r) →
    ∃ c : ℝ, c = ((r : ℝ) - 1) / (4 * (f.choose r : ℝ) * ((r : ℝ) - 1) + 1) ∧ 0 < c ∧
    ∃ t₀ : ℕ, ∀ t : ℕ, t₀ ≤ t →
    ∀ (n : ℕ) (H : Finset (Finset (Fin n))),
      (∀ e ∈ H, e.card = r) →
      (¬ ∃ φ : Fin f ↪ Fin n, ∀ e : Finset (Fin f), e.card = r → (e ∈ F ↔ e.map φ ∈ H)) →
      (¬ ∃ U : Fin r → Finset (Fin n), (Pairwise fun i j => Disjoint (U i) (U j)) ∧
          (∀ i, (U i).card = t) ∧
          ∀ u : Fin r → Fin n, (∀ i, u i ∈ U i) → Finset.univ.image u ∈ H) →
      (¬ ∃ U : Fin r → Finset (Fin n), (Pairwise fun i j => Disjoint (U i) (U j)) ∧
          (∀ i, (U i).card = t) ∧
          ∀ u : Fin r → Fin n, (∀ i, u i ∈ U i) →
            Finset.univ.image u ∈ (Finset.univ : Finset (Fin n)).powersetCard r \ H) →
      Real.logb 2 n < ((t : ℝ) + 1) ^ ((r : ℝ) - 1 - c)
```

The complement condition is written as membership in `powersetCard r \ H`, which is literally `P1.compl r H`.
Transversals of disjoint parts are automatically r-sets, so this is the same as `∉ H`.

## 7. Part (D-v2) of Theorem D: self-contained forms and a second statement

Part (D-v2) of Theorem D and Corollary D′ were formalized after this audit, in `StatementsV2.lean`,
`TheoremDv2.lean`, `FinalV2.lean`, `IndependentV2/Statement.lean` and `BridgeV2.lean`. No file audited above was
changed. The same safeguards were applied:

- **Self-contained statements.** `amir_shapira_tyomkyn_explicit_v2` (every witness order n satisfies
  log₂ n < r·2^{r+5}(2f)^f · t^{r−1−1/(M+1)} (log₂ t)^{M/(M+1)} for every integer t ≥ 2 with
  t·log₂ t ≥ 2^{M+1}) and `amir_shapira_tyomkyn_quantitative_v2` (every c < 1/(M+1): ∃ t₀ ∀ t ≥ t₀,
  log₂ n < t^{r−1−c}) are stated with exactly the hypotheses of `amir_shapira_tyomkyn_quantitative` in §6
  (r-uniform H on `Fin n`, no induced copy via `Fin f ↪ Fin n`, no K^{(r)}(t,…,t) in H or in
  `powersetCard r \ H`), using only Lean core and Mathlib. The audit (`verification/Audit.lean`) confirms that their
  statements reach no `P1Lean` constant.
- **Second statement, proved equivalent.** `ASTv2Indep.TheoremDv2` / `TheoremDv2R` (`IndependentV2/Statement.lean`,
  Mathlib only) model r-graphs as `Set (Finset V)` on any finite type, induced copies as injective functions,
  and K^{(r)}(t,…,t) as a subgraph embedding of `Fin r × Fin t`. `P1.BridgeV2.witness_iff` proves that the
  resulting witness notion equals `P1.RamseyWitness`, and `P1.BridgeV2.indep_iff_spec` /
  `P1.BridgeV2.indepR_iff_specR` prove the two statements equivalent to `P1.Spec.theoremDv2_ramsey` /
  `P1.Spec.theoremDv2_ramseyR`. Unlike A and B, this second statement was written in the same project, not in
  isolation; it is a cross-check of the modelling choices, not an independent formalization in the sense of §1.

`lake env lean P1Lean/BridgeV2.lean` prints 8 `#print axioms` lines, each reading
`[propext, Classical.choice, Quot.sound]`.

## 8. Build

`lake build` (full) completes successfully (18335 jobs, with the modules of part (D-v2)). `P1Lean/AST.lean` and the two `Independent` copies compile
with no warnings beyond the Mathlib "consider adding `module`" notices. There are no `declaration uses 'sorry'`
warnings: `Statements.lean` contains only `Prop`-valued specifications, and the unproved Theorem B is recorded as
definitions only, in `Supplementary/TheoremBStatement.lean`. The only other warnings are pre-existing linter and
deprecation warnings in `Lemma61.lean`: unused section variables, unused `hF`/`hH`, and deprecated
`dif_pos`, `if_true`/`if_false` and `push_neg`.

`lake env lean P1Lean/AST.lean` prints the 23 `#print axioms` lines at the end of the file, each reading
`[propext, Classical.choice, Quot.sound]`.

When the bridge was added, the only existing file modified was `P1Lean.lean`, to add the three imports; the files of part (D-v2) were later added in the same way (five imports).
