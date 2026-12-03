# Reading notes: Amir–Shapira–Tyomkyn, "Two Erdős–Hajnal-type theorems in hypergraphs"

Source: arXiv:1805.07781v1 (PDF, 20 May 2018), read via `pdftotext`. No other source was used.
(Overbars are lost in the text extraction. Where the paper writes "G nor Ḡ" the extraction shows "G nor G".)

## Quotes relied on

1. Abstract: "Let R_r(t) denote the size of the largest non-universal r-graph G so that neither G nor its
   complement contain a complete r-partite subgraph with parts of size t."
2. §1 (Intro): "random graphs are universal ..., that is, they contain an induced copy of every fixed graph H,
   it is natural to ask what happens if we assume that G is non-universal, or equivalently, that it is
   induced H-free for some fixed H."
3. §1.2 (r = 3): "let R_{3,F}(t) denote the size of the largest induced F-free 3-graph G, so that neither G
   nor Ḡ contain a copy of K^{(3)}_{t,t,t}. So the question posed at the end of the previous paragraph is
   equivalent to asking if for every fixed F we have R_{3,F}(t) ≤ 2^{o(t^2)}, and the results of [6, 16]
   establish that this is indeed the case."
4. §1.2 (general r): "Letting K^{(r)}_{t,...,t} denote the complete r-partite r-graph with parts of size t,
   we define R_{r,F}(t) to be the size of the largest induced F-free r-graph G, so that neither G nor Ḡ
   contain a copy of K^{(r)}_{t,...,t}. It follows from [7], which establishes that in every r-graph G on
   2^{Ω(t^{r−1})} vertices with density 1/2 we can find a K^{(r)}_{t,...,t}, that
   R_{r,F}(t) ≤ 2^{O(t^{r−1})}. (1)"
5. The question (end of §1.2): "The most natural question is if one can extend the results of [6, 16] by
   showing that R_{r,F}(t) ≤ 2^{o(t^{r−1})} for every r ≥ 4 (the case r = 3 was handled in [6, 16]).
   We should mention that [6] conjectured that in fact R_{r,F}(t) ≤ 2^{t^{r−2+o(1)}}."
6. Conventions (§1.3): "Throughout the paper, log denotes the natural logarithm, N stands the set of positive
   integers, and for n ∈ N we write [n] for the set of integers {1, . . . , n}."
   §2: "As usual, we use Ḡ to denote the complement of a 3-graph G."
7. Use of R in §4 (shows that "size" means the number of vertices and that the maximum is attained):
   "Let n = R_{r−1,F}(c0 t) ... Let G to be an (r − 1)-graph on n vertices which is induced F-free and
   such that G and Ḡ do not contain a K^{(r−1)}_{c0 t,...,c0 t}." Also: "suppose for a contradiction that
   G+ contains a copy of K^{(r)}_{t,...,t} on vertex classes Q1, . . . , Qr ⊆ V(G+)", and "To summarize,
   the r-graph G+ has N = n^{c1 t} vertices, ... it is induced F+-free, and neither G+ nor its complement
   contain a copy of K^{(r)}_{t,...,t}. Therefore, R_{r,F+}(t) ≥ N".
8. §4, Claim 4.5 proof: "does not contain a complete or empty r-partite subgraph of polynomial size". This
   confirms that containing K is subgraph (non-induced) containment, applied to G and to its complement.

## Modelling decisions

- **r-graph**: `UHypergraph r V` is a set of `Finset V`s, each of cardinality `r`. There are no loops or
  multi-edges. Witness graphs G live on `Fin n`. Any n-vertex r-graph is isomorphic to one on `Fin n`, and
  every notion used here is isomorphism-invariant, so the labelled vertex set loses nothing. The paper's
  [n] = {1..n} vs `Fin n` = {0..n−1} makes no difference.
- **F**: ranges over **all** r-graphs on a finite vertex set `Fin k`, for any k ≥ 0. The paper says
  "for every fixed F" and imposes no nontriviality condition in the question. Degenerate F are harmless:
  - If k < r (this includes k = 0), F has no edges and embeds induced into every G with ≥ k vertices. So
    witnesses have fewer than k vertices and the bound holds trivially.
  - When k = 0 there are no witnesses at all, and the witness formulation is vacuously true.
  Restricting to "nontrivial" F would give an equivalent statement.
- **Complement** Ḡ: all r-subsets that are not edges of G (`UHypergraph.compl`).
- **Induced copy of F** (`InducedContains`): an injective map φ : V(F) ↪ V(G) such that for every r-subset
  e of V(F), e ∈ E(F) ↔ φ(e) ∈ E(G). "Induced F-free" means no such φ exists.
- **Copy of K^{(r)}_{t,...,t}** (`Contains G (completePartite r t)`): **non-induced**, i.e. a subgraph
  copy. Quotes 1, 7 and 8 support this: "complete r-partite subgraph", "copy ... on vertex classes
  Q1..Qr", "complete or empty r-partite subgraph". An induced version would make no sense either, because
  K^{(r)} has non-edges within parts and the "G or Ḡ" symmetry relies on subgraph containment.
  K^{(r)}_{t,...,t} is modelled on `Fin r × Fin t`, with edges the transversals {(i, g i) : i < r}. An
  injective copy forces r disjoint parts of size t, each containing all r-sets that take one vertex from
  every part.
- **R_{r,F}(t)**: "size of the largest ... r-graph G" means the number of vertices (quote 7). `IsWitness r F t n`
  says some r-graph on `Fin n` is induced F-free and neither it nor its complement contains a copy of K.
  `R r F t := sSup {n | IsWitness r F t n}`.
- **Finiteness**: the paper takes "largest" to exist. That holds for t ≥ 1 by the hypergraph
  Kővári–Sós–Turán / Erdős bound [7] quoted in (1), uniformly in F. It is not proved in the Lean file.
  To avoid the junk value sSup = 0 when the set is unbounded, the primary statement is phrased over **all
  witnesses** (`SubexpBound`), with no sSup involved. The R-based form `SubexpBoundR` asserts
  `RFinite` (BddAbove) explicitly as well as the bound. The theorem `subexpBound_iff_R` proves the two forms
  are equivalent, and `ASTQuestion_iff_R` lifts this to the full question. If the witness set is empty,
  sSup ∅ = 0 in ℕ, which is harmless since an empty set satisfies every upper bound.
- **t = 0**: the paper ignores it. K_{0,...,0} is the empty r-graph, contained in every G, so there are no
  witnesses. The asymptotic statement only concerns large t anyway.
- **o(·)**: made precise as
  `∀ ε > 0, ∃ T, ∀ t ≥ T, ∀ n, IsWitness r F t n → n ≤ 2^(ε · t^(r−1))`,
  using a real exponent (`Real.rpow`, base 2). This is "log₂ R_{r,F}(t) = o(t^{r−1})" with T allowed to
  depend on r, F and ε. The paper uses natural logs (quote 6), but writes the bound with base 2. o(·) in
  the exponent is base-independent, since changing the base rescales ε by a constant.
- **Quantifiers**: ∀ r ≥ 4, ∀ F (an r-graph), ∀ ε > 0, ∃ T, ∀ t ≥ T. This matches "for every fixed F"
  (quote 3) and "for every r ≥ 4" (quote 5).
- **Variants**:
  - `ASTQuestion3` (r ≥ 3): the paper says r = 3 is settled by [6,16].
  - `ASTQuestion2` (r ≥ 2): for r = 2 the bound 2^{o(t)} is the graph Erdős–Hajnal-type bi-clique
    statement. The paper does not discuss it, and its known status is not taken from this paper.
  - Generic `ASTQuestionFrom r₀`.
  - Proved implications: `ASTQuestion2 → ASTQuestion3 → ASTQuestion`.

## Sanity lemmas (all proved, no `sorry`)

- `complete_contains_completePartite`: K^{(r)}_{t..t} sits inside the complete r-graph, so containment can
  hold.
- `empty_not_contains_completePartite`: containment can fail (t ≥ 1).
- `isWitness_empty`: for r, t ≥ 1, the empty r-graph on r t − 1 vertices witnesses R_{r,K_r}(t) ≥ r t − 1,
  where F = K^{(r)}_r is a single edge.
  - It is induced F-free because it has no edges.
  - It contains no K^{(r)}_{t..t} because it has no edges and t ≥ 1.
  - Its complement contains no K^{(r)}_{t..t} because there are too few vertices.
  `R_ge` turns this into a lower bound on `R` under `RFinite`.
- `not_ASTQuestionFrom_one`: the r = 1 analogue is **false**. There t^{r−1} = 1, yet R_{1,K_1}(t) ≥ t − 1.
  So the formal o(t^{r−1}) bound is a genuine restriction and not vacuous by construction.

## Ambiguities and how they were resolved

1. Abstract's R_r(t) ("largest non-universal r-graph") vs. §1.2's R_{r,F}(t). The question is stated for
   R_{r,F}(t) with F fixed, so the formalization uses R_{r,F}. Read literally, R_r(t) would be a sup over
   all F. Including degenerate F that make "non-universal" trivial, it is essentially the plain Ramsey-type
   quantity without the F-restriction, and is not what the question is about.
2. "Size" = number of vertices, not edges. Resolved by quote 7.
3. Induced vs non-induced containment of K: non-induced, resolved by quotes 1, 7 and 8. Containment of F is
   explicitly induced.
4. "Largest" presupposes finiteness. This is handled by the witness formulation plus explicit `RFinite` in
   the R form.
5. Which F: all r-graphs. Trivial F make the statement easier, never harder, so this is the natural (and
   strongest-in-F) reading.

## Strongest / weakest reasonable readings

- **Formalized (standard) reading**: for each r ≥ 4 and each fixed F, log R_{r,F}(t) / t^{r−1} → 0.
- **Stronger readings (not intended)**:
  - Uniform in F, i.e. T independent of F. This is not intended, and it is false. A random r-graph on
    N = 2^{c t^{r−1}} vertices avoids K in both G and Ḡ, and it is trivially induced F-free for any F
    with more than N vertices. So no T works for all F at once. Footnote 3 is consistent with this: the
    r = 3 bound 2^{t^{2−c(F)}} has c(F) → 0 as |V(F)| grows.
  - The [6] conjecture R_{r,F}(t) ≤ 2^{t^{r−2+o(1)}}. The paper mentions it separately as a stronger
    statement.
- **Weaker readings**:
  - Only for r = 4, or for "some" r ≥ 4. The paper asks "for every r ≥ 4".
  - Only along a subsequence of t (liminf instead of lim). The plain o(·) means a full limit, so this is
    rejected.
  - Restricting to nontrivial F is equivalent, as noted above.
- Base of exponent/log, [n] vs Fin n, and labelled vs unlabelled graphs are all immaterial.
