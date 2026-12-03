# Literature and novelty audit

*An entropy-defect blow-up lemma for hypergraphs and a question of Amir, Shapira and Tyomkyn.* Search date: **2 December 2026**.

**Scope.** This audit concerns the r-uniform hypergraph question of Amir–Shapira–Tyomkyn (AST) for r ≥ 4. It does not concern the classical Erdős–Hajnal conjecture for graphs, which remains open. It also does not concern the Conlon–Fox–Sudakov conjecture R_{r,F}(t) ≤ 2^{t^{r−2+o(1)}}, which also remains open.

## 1. What was searched

- **Primary sources, read in full text:**
  - AST, arXiv:1805.07781
  - Conlon–Fox–Sudakov (CFS), arXiv:1104.5544
  - Rödl–Schacht (RS), RSA 2012 (author's PDF)
  - Reiher–Rödl–Schacht (RRS), arXiv:1607.07068, and Reiher's survey, arXiv:1901.04027
  - Mubayi, arXiv:2611.33108
  - Fox–Wigderson–Zhou (FWZ), arXiv:2605.23301
- **Citation tracking (Semantic Scholar):** works citing AST and FWZ. These are Gishboliner–Shapira–Wigderson 2508.09969, Gishboliner–Honest 2503.21052, Bucić–Fox–Pham 2403.08303, Gishboliner–Tomon 2109.04944 and Shapira–Yuster 2609.01498. None treats R_{r,F}(t) for r ≥ 4.
- **Also checked, not relevant:**
  - Arnold–Gishboliner–Sudakov 2406.04154
  - 2026 uniform-Turán papers: 2611.06964, 2605.15105, 2610.28574
  - arXiv:2609.26563
- **arXiv API, sorted by date:**
  - search terms: Erdős–Hajnal with hypergraph(s), "tri-dense", "complete partite" with hypergraphs, blow-up/blowup with hypergraphs, "almost monochromatic", Nikiforov with hypergraph, and induced with homogeneous with hypergraph;
  - Mubayi's recent listings.
- **General web search:** several phrasings of the AST bound and question.

## 2. What the related works prove

| Work | Content relevant here |
|---|---|
| AST (JCTB 146 (2021), 417–438) | Defines R_{r,F}(t). §1.2 asks whether R_{r,F}(t) ≤ 2^{o(t^{r−1})} for every r ≥ 4. Gives the lower bound t^{Ω(t^{r−2})} by stepping up (Cor. 1.4) and recalls the CFS conjecture. |
| RS (RSA, 2012) | Thm 4: a relative blow-up lemma for **3-graphs relative to a graph**, with K√(log n) parts and K → ∞ as the defect β → 0, independently of the triangle density. Proves the case r = 3 with 2^{t²/f(t)}, f of inverse-Ackermann type. Ends: "new ideas seem to be needed". |
| CFS (JCTB, 2012) | Case r = 3 with 2^{t^{2−c(F)}}. Proves a 3-uniform embedding lemma with ε polynomial in ρ (Lemma 2.1) and a quantitative RS Thm 4 (Lemma 3.3). Lower bound 2^{Ω(t^{r−2})}. §5: the k-uniform embedding lemma extends, but "the real stumbling block … is Lemma 3.3". |
| KRS (JCTA, 2002); RRS (IMRN, 2018) | Together they give the one-sided top-level statement π_{k−1}(F) = 0 for every k-graph F. RRS state that it "essentially follows" from KRS or from routine hypergraph regularity, with tower-type dependence. |
| Mubayi (arXiv, v1 24 Nov 2026, unrefereed) | Hypergraph Nikiforov theorem: a·n^h copies of H force H[t] with t ≥ b(H,a)(log n)^{1/(k−1)}. Key tool: the pattern inequality ρ_full ≥ Q^{−1/p} (Lemma 4). The constant does not improve as a relative defect tends to 0. Does not mention AST, RS Thm 4 or CFS Lemma 3.3. |
| FWZ (arXiv, May 2026) | **Graphs only.** New proof of Nikiforov's theorem with improved bounds. Calls the hypergraph extension an outstanding open problem. Does not address AST. |

## 3. Tiered classification of the manuscript's content

1. **Known.**
   - Mubayi's pattern inequality, which is re-proved in full.
   - The qualitative k-uniform induced embedding lemma for polyad-dense H and H̄ (CFS §5; RRS/KRS).
   - The RS/CFS density-dichotomy scheme.
   - The case r = 3. Nothing new is claimed for r ≤ 3.
2. **Independently formalized known mathematics.** Lean proofs of Mubayi's inequality (as an intermediate step of Theorem 1) and of the embedding lemma in the explicit form proved here.
3. **New quantitative refinements, modest and possibly folklore.**
   - The explicit polynomial ε = ρ^{C(f,k)}(2f)^{−f}/4 in the embedding lemma for k ≥ 4, with a short regularity-free fibre proof. No written version was found; it is likely familiar to experts.
   - The entropy form ρ_full ≥ 2^{−H(J(X))/p} of Mubayi's inequality.
4. **Apparently new theorems.**
   - **Theorem 1 (Entropy-Defect Blow-up Lemma)** and Corollaries 2–3. These are the central new contribution. The new ingredient is the entropy split H(J) ≤ k s^{k−1} + σ′ s^k h(η′).
   - The power saving log₂ R_{r,F}(t) < (t+1)^{r−1−c}, with c = (r−1)/(4M(r−1)+1) and M = C(|V(F)|, r), for r ≥ 4.
   - Theorem B, a k-uniform RS Thm 4. It also appears new for k ≥ 4, but it is **not formally verified** and nothing in the main line depends on it.
5. **Resolution of the AST question.** Theorem C: R_{r,F}(t) ≤ 2^{o(t^{r−1})} for every r ≥ 4 and every r-graph F. In every source checked, the question was open on the search date. Its novelty rests entirely on Theorem 1: given a defect-sensitive relative blow-up lemma, the bare o(·) answer follows from the standard dichotomy together with any qualitative embedding lemma. The polynomial ε is needed only for the explicit power saving.

**Formal status.** Theorem 1, Corollaries 2–3, the embedding lemma, Theorems C and D, and the top-level theorem `amir_shapira_tyomkyn_question` are checked in Lean 4 (v4.37.0-rc1, Mathlib 31ce06e). They depend only on the axioms propext, Classical.choice and Quot.sound. The top-level statement was compared against two independent formalizations of the question, each made independently from the Amir–Shapira–Tyomkyn paper alone, without access to our formalization. Further verification evidence is documented in VERIFICATION.md. Theorem B is not verified. The formalization certifies correctness relative to its trusted base, not novelty.

## 4. Residual priority risks

- **High priority risk around Mubayi's preprint.** Theorem 1 is a short refinement of a lemma posted eight days before the search date. Mubayi, or others in the area, may already have it or may find it quickly. FWZ also expressed cautious optimism that their method adapts to hypergraphs.
- **The deduction is natural.** Once a defect-sensitive blow-up lemma exists, the step to AST is the standard CFS dichotomy. Concurrent independent work is plausible.
- **Recent work may not yet be indexed.** Citation indices showed no works citing Mubayi; this is expected eight days after posting, but it is uninformative.
- **The folklore status of the polynomial-ε embedding lemma is unresolved.** It is presented as a short proof of a known fact.

## 5. Limits of the search

- **Not searched:**
  - MathOverflow, except indirectly through general web search
  - talks, slides and recorded seminars
  - conference abstracts (e.g. Eurocomb, RS&A)
  - theses
  - unpublished or privately circulated work
- **Search tools:** the search relied on arXiv, Semantic Scholar and general web search. Recent non-arXiv journal articles could be missed.
- **Who did the search:** the literature search and the reading of the sources were done with AI assistance (Anthropic Claude models). No human expert has reviewed the novelty assessment. Direct inquiry with the authors of AST, CFS and Mubayi is the intended next check.
