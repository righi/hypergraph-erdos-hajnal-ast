# Literature and novelty audit

*An entropy-defect blow-up lemma for hypergraphs and a question of Amir, Shapira and Tyomkyn.* Original search date: **2 December 2026**; re-checked on **4 December 2026** (see §1).

**Scope.** This audit concerns the r-uniform hypergraph question of Amir–Shapira–Tyomkyn (AST) for r ≥ 4. It does not concern the classical Erdős–Hajnal conjecture for graphs, which remains open. It also does not concern the Conlon–Fox–Sudakov conjecture R_{r,F}(t) ≤ 2^{t^{r−2+o(1)}}, which also remains open.

## 1. What was searched

- **Primary sources, read in full text:**
  - AST, arXiv:1805.07781
  - Conlon–Fox–Sudakov (CFS), arXiv:1104.5544
  - Rödl–Schacht (RS), RSA 2012 (author's PDF)
  - Reiher–Rödl–Schacht (RRS), arXiv:1607.07068, and Reiher's survey, arXiv:1901.04027
  - Mubayi, arXiv:2611.33108 (v1; still the only version on 4 December 2026)
  - Fox–Wigderson–Zhou (FWZ), arXiv:2605.23301
  - Eriksson, AIRR.SCIENCE record ARR-2026-5YWR6ZMHE98PQBAM (Zenodo, doi:10.5281/zenodo.24650475) and its code repository at v1.0.0 (added 4 December 2026)
- **Citation tracking (Semantic Scholar; OpenAlex added 4 December 2026):** works citing AST, CFS, FWZ and Mubayi.
  - AST citers: Gishboliner–Shapira–Wigderson 2508.09969, Gishboliner–Honest 2503.21052, Bucić–Fox–Pham 2403.08303, Gishboliner–Tomon 2109.04944 and Shapira–Yuster 2609.01498 (search of 2 December).
  - Later index entries: "Disperse hypergraphs" (CPC 2025), 2609.16767 (citing CFS) and 2612.03689 (citing FWZ, graphs).
  - None treats R_{r,F}(t) for r ≥ 4.
  - On 4 December 2026, neither index listed any work citing Mubayi's preprint.
- **Also checked, not relevant:**
  - Arnold–Gishboliner–Sudakov 2406.04154
  - 2026 uniform-Turán papers: 2611.06964, 2605.15105, 2610.28574
  - arXiv:2609.26563
- **arXiv API, sorted by date:**
  - search terms: Erdős–Hajnal with hypergraph(s), "tri-dense", "complete partite" with hypergraphs, blow-up/blowup with hypergraphs, "almost monochromatic", Nikiforov with hypergraph, induced with homogeneous with hypergraph, and (4 December) Tyomkyn, "pattern inequality", entropy with blow-up;
  - Mubayi's recent listings;
  - on 4 December 2026, the 400 newest math.CO submissions (27 November – 3 December 2026), screened by title.
- **General web search:** several phrasings of the AST bound and question.

## 2. What the related works prove

| Work | Content relevant here |
|---|---|
| AST (JCTB 146 (2021), 417–438) | Defines R_{r,F}(t). §1.2 asks whether R_{r,F}(t) ≤ 2^{o(t^{r−1})} for every r ≥ 4. Gives the lower bound t^{Ω(t^{r−2})} by stepping up (Cor. 1.4) and recalls the CFS conjecture. |
| RS (RSA, 2012) | Thm 4: a relative blow-up lemma for **3-graphs relative to a graph**, with K√(log n) parts and K → ∞ as the defect β → 0, independently of the triangle density. Proves the case r = 3 with 2^{t²/f(t)}, f of inverse-Ackermann type. Ends: "new ideas seem to be needed". |
| CFS (JCTB, 2012) | Case r = 3 with 2^{t^{2−c(F)}}. Proves a 3-uniform embedding lemma with ε polynomial in ρ (Lemma 2.1) and a quantitative RS Thm 4 (Lemma 3.3). Lower bound 2^{Ω(t^{r−2})}. §5: the k-uniform embedding lemma extends, but "the real stumbling block … is Lemma 3.3". |
| KRS (JCTA, 2002); RRS (IMRN, 2018) | Together they give the one-sided top-level statement π_{k−1}(F) = 0 for every k-graph F. RRS state that it "essentially follows" from KRS or from routine hypergraph regularity, with tower-type dependence. |
| Mubayi (arXiv, v1 24 Nov 2026, unrefereed) | Hypergraph Nikiforov theorem: a·n^h copies of H force H[t] with t ≥ b(H,a)(log n)^{1/(k−1)}. Key tool: the pattern inequality ρ_full ≥ Q^{−1/p} (Lemma 4). The constant does not improve as a relative defect tends to 0. Does not mention AST, RS Thm 4 or CFS Lemma 3.3, and contains no entropy formulation. |
| FWZ (arXiv, May 2026) | **Graphs only.** New proof of Nikiforov's theorem with improved bounds. Calls the hypergraph extension an outstanding open problem; Mubayi's preprint has since addressed it. Does not address AST. |
| Eriksson (AIRR.SCIENCE registry, v1 25 Nov 2026; self-described as not peer reviewed) | Lean 4 proofs of elementary arithmetic and definitional identities that occur in Mubayi's argument, and exact-rational computer checks of Mubayi's pattern inequality on a few small explicit instances (k = 2, 3; s = 2). It contains no Lean statement of Mubayi's Lemma 4. "Pattern-entropy" there means log₂ of the pattern-count bound, not Shannon entropy. Does not address induced F-freeness or AST. |

## 3. Tiered classification of the manuscript's content

1. **Known.**
   - Mubayi's pattern inequality, which is re-proved in full.
   - The qualitative k-uniform induced embedding lemma for polyad-dense H and H̄ (CFS §5; RRS/KRS).
   - The RS/CFS density-dichotomy scheme.
   - The case r = 3, due to RS and CFS. No new result is claimed for r ≤ 3. For r = 3 and 4 ≤ f ≤ 23 (4 ≤ f ≤ 85 for Corollary D′) the explicit exponents of Theorem D exceed the one stated by CFS (Theorem 3.1, δ = 1/(55f²); paper, §1.2); this is an observation about explicit exponents only, with no new mechanism for r = 3 and no progress towards the CFS conjecture.
2. **Independently formalized known mathematics.** Lean proofs of Mubayi's inequality, for all k and s (as an intermediate step of Theorem 1), and of the embedding lemma in the explicit form proved here. The AIRR deposit of Eriksson (§2) machine-checks related elementary identities but does not state Mubayi's inequality in Lean. We do not claim priority for formalizing it.
3. **New quantitative refinements, modest and possibly folklore.**
   - The explicit polynomial ε = ρ^{C(f,k)}(2f)^{−f}/4 in the embedding lemma for k ≥ 4, with a short regularity-free fibre proof. No written version was found; it is likely familiar to experts.
   - The entropy form ρ_full ≥ 2^{−H(J(X))/p} of Mubayi's inequality.
4. **Apparently new theorems.**
   - **Theorem 1 (Entropy-Defect Blow-up Lemma)** and Corollaries 2–3. These are the central new contribution. The new ingredient is the entropy split H(J) ≤ k s^{k−1} + σ′ s^k h(η′) (Lemma 4.1).
   - A power saving log₂ R_{r,F}(t) ≤ t^{r−1−c} with c = c(F) > 0, for every r ≥ 4. We found no earlier bound of this form for r ≥ 4; even the weaker o(t^{r−1}) was open. Its novelty derives from Theorem 1, and we do not claim the exponent is optimal.
     - Part (D-v1) of Theorem D gives c = (r−1)/(4M(r−1)+1), with M = C(|V(F)|, r).
     - Part (D-v2) and Corollary D′ give every c < 1/(M+1) (see the note below).
   - Theorem B, a k-uniform RS Thm 4. It also appears new for k ≥ 4, but it is **not formally verified** and nothing in the main line depends on it.
5. **Resolution of the AST question.** Theorem C: R_{r,F}(t) ≤ 2^{o(t^{r−1})} for every r ≥ 4 and every r-graph F. In every source checked, the question was open on 2 December 2026, and the re-check of 4 December 2026 found no other answer. Its novelty rests entirely on Theorem 1: given a defect-sensitive relative blow-up lemma, the bare o(·) answer follows from the standard dichotomy together with any qualitative embedding lemma. The polynomial ε is needed only for the explicit power saving.

**Note on Theorem D, part (D-v2).**
- Part (D-v2) is a re-optimisation of the proof of part (D-v1). It uses the same lemmas — the embedding lemma, the density dichotomy and Corollary 2 — with the parameter ρ chosen as a function of t rather than as a power of log n.
- This gives log₂ R_{r,F}(t) < r·2^{r+5}(2f)^f · t^{r−1−1/(M+1)} (log₂ t)^{M/(M+1)} for all integers t ≥ 2 with t·log₂ t ≥ 2^{M+1}. Hence every c < 1/(M+1) is achievable for large t (Corollary D′). It is numerically weaker than (D-v1) below a very large crossover value of t.
- No new mathematical idea is claimed for this part. Proposition 7.3 shows that 1/(M+1) is the limit of this particular optimisation route only; it is not a barrier for R_{r,F}(t) or for the method.

**Formal status.**
- Theorem 1, Corollaries 2–3, the embedding lemma, Theorem C, Theorem D (both parts), Corollary D′, and the top-level theorems `amir_shapira_tyomkyn_question`, `amir_shapira_tyomkyn_quantitative`, `amir_shapira_tyomkyn_explicit_v2` and `amir_shapira_tyomkyn_quantitative_v2` are checked in Lean 4 (v4.37.0-rc1, Mathlib 31ce06e).
- They depend only on the axioms propext, Classical.choice and Quot.sound.
- The top-level statement was compared against two independent formalizations of the question, each made independently from the Amir–Shapira–Tyomkyn paper alone, without access to our formalization. For part (D-v2), a second Mathlib-only statement was proved equivalent to the project's specification. Further verification evidence is documented in VERIFICATION.md.
- Not formalized: Proposition 7.3 and the variant constant in Remark 7.2 (proved on paper only). Theorem B is not verified.
- The formalization certifies correctness relative to its trusted base, not novelty.

## 4. Residual priority risks

- **Priority risk around Mubayi's preprint.** Theorem 1 is a short refinement of a lemma posted eight days before the original search date. Mubayi, or others in the area, may already have it or may find it quickly. The re-check of 4 December 2026 found no such work, but that is weak evidence at this age. FWZ also expressed cautious optimism that their method adapts to hypergraphs.
- **The deduction is natural.** Once a defect-sensitive blow-up lemma exists, the step to AST is the standard CFS dichotomy. Concurrent independent work on AST-type questions is plausible.
- **Recent work may not yet be indexed.** On 4 December 2026, ten days after Mubayi's preprint appeared, neither OpenAlex nor Semantic Scholar listed any work citing it, and the arXiv math.CO screen to 3 December found none. At this age that is still weak evidence.
- **The folklore status of the polynomial-ε embedding lemma is unresolved.** It is presented as a short proof of a known fact.

## 5. Limits of the search

- **Not searched:**
  - MathOverflow, except indirectly through general web search
  - talks, slides and recorded seminars
  - conference abstracts (e.g. Eurocomb, RS&A)
  - theses
  - unpublished or privately circulated work
- **Search tools:** the search relied on arXiv, Semantic Scholar, OpenAlex and general web search. Recent non-arXiv journal articles could be missed. Citation indices lag recent preprints.
- **Who did the search:** the literature search and the reading of the sources were done with AI assistance (Anthropic Claude models). No human expert has reviewed the novelty assessment.
- **Private communication:** this audit relies only on published and publicly posted sources; it does not rely on any private communication.
