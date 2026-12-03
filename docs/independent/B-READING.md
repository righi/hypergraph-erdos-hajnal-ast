# Reading notes: Amir–Shapira–Tyomkyn, arXiv:1805.07781v1

Source: arXiv PDF of 1805.07781v1 (20 May 2018), "Two Erdős–Hajnal-type Theorems in Hypergraphs",
Michal Amir, Asaf Shapira, Mykhaylo Tyomkyn. Nothing else was consulted.

## Exact quotes

Abstract:
> Let R_r(t) denote the size of the largest non-universal r-graph G so that neither G nor its
> complement contain a complete r-partite subgraph with parts of size t.

§1 (the meaning of "non-universal"):
> ... it is natural to ask what happens if we assume that G is non-universal, or equivalently, that it
> is induced H-free for some fixed H.

§1.2, the r = 3 definition:
> It will be more convenient to switch gears at this point, and let R_{3,F}(t) denote the size of the
> largest induced F-free 3-graph G, so that neither G nor \bar G contain a copy of K^{(3)}_{t,t,t}. So
> the question posed at the end of the previous paragraph is equivalent to asking if for every fixed F
> we have R_{3,F}(t) ≤ 2^{o(t^2)}, and the results of [6, 16] establish that this is indeed the case.

where K^{(3)}_{t,t,t} is
> the complete 3-partite 3-graph with each part of size t.

§1.2, the general definition:
> As discussed in [6], it is natural to consider the corresponding problem in general r-graphs.
> Letting K^{(r)}_{t,...,t} denote the complete r-partite r-graph with parts of size t, we define
> R_{r,F}(t) to be the size of the largest induced F-free r-graph G, so that neither G nor \bar G
> contain a copy of K^{(r)}_{t,...,t}.

Cited bounds:
> It follows from [7], which establishes that in every r-graph G on 2^{Ω(t^{r−1})} vertices with
> density 1/2 we can find a K^{(r)}_{t,...,t}, that R_{r,F}(t) ≤ 2^{O(t^{r−1})}. (1)
> It was shown in [6] that there is an r-graph F satisfying R_{r,F}(t) ≥ 2^{Ω(t^{r−2})}. (2)

Footnote 3 (r = 3 known results):
> While the proof in [16] obtained the bound R_{3,F}(t) ≤ 2^{t^2/f(t)} with f(t) an inverse
> Ackermann-type function ..., the proof in [6] gave the improved bound R_{3,F}(t) ≤ 2^{t^{2−c}} where
> c = c(F) is a constant that depends only on F (but goes to zero with |V(F)|).

Their results: Theorem 1.2 (∃ F, R_{3,F}(t) ≥ t^{Ω(t)}), Theorem 1.3 (step-up, r ≥ 4:
R_{r,F+}(t) ≥ (R_{r−1,F}(ct))^{ct}), Corollary 1.4 (∀ r ≥ 3 ∃ F, R_{r,F}(t) ≥ t^{Ω(t^{r−2})}).

**The question** (end of §1.2):
> It would be very interesting to further narrow the gap between (1) and Corollary 1.4. The most
> natural question is if one can extend the results of [6, 16] by showing that
> R_{r,F}(t) ≤ 2^{o(t^{r−1})} for every r ≥ 4 (the case r = 3 was handled in [6, 16]). We should
> mention that [6] conjectured that in fact R_{r,F}(t) ≤ 2^{t^{r−2+o(1)}}.

Conventions (§1.3): "log denotes the natural logarithm, N stands the set of positive integers";
"We are following the common practice of ignoring rounding issues". §2: "As usual, we use \bar G to
denote the complement of a 3-graph G." Proof of Claim 4.5 writes "K^{(r)}_{r+1}-free" for an induced
freeness condition (harmless, F complete).

## Modelling decisions

1. **r-graphs.** `UHypergraph r V` = a set of `Finset V` each of card `r` (a standard, minimal
   encoding; no Mathlib hypergraph library is used). Complement = all r-sets that are not edges
   (`compl_compl` proved).
2. **Vertex sets.** R depends only on the number of vertices, so host graphs live on `Fin n`;
   the forbidden F lives on `Fin k` and the question quantifies over all `k` and all F on `Fin k`
   (every finite r-graph is isomorphic to one of these). "Fixed F" = F quantified before ε, t.
3. **Induced copy.** `ContainsInduced G F` := ∃ injective `f : Fin k ↪ V` with
   `e ∈ F.edges ↔ e.map f ∈ G.edges` for all `e`. Induced F-free = its negation. (Sanity: every G
   contains itself induced; complementing both sides preserves induced containment.)
4. **Containing K^{(r)}_{t,…,t}.** "Contain a copy" is read as ordinary (not induced) subgraph
   containment, as in the Erdős [7] density statement the paper uses for (1) and in the proof of
   Prop. 4.1 ("G^+ contains a copy of K_{t,...,t} on vertex classes Q_1,…,Q_r"). Formalized as r
   pairwise disjoint sets `Q i` of size exactly t such that every transversal (image of a choice
   function `x` with `x i ∈ Q i`) is an edge. Containing a larger such graph implies containing one
   with parts exactly t, so "size exactly t" vs "at least t" is immaterial.
5. **R_{r,F}(t).** "The size of the largest ... G" = largest number of vertices. Two forms:
   - `R r F t : ℕ∞ := ⨆ n with an admissible G on Fin n, n`. `⊤` if unbounded, `0` if no admissible
     G exists (e.g. t = 0, or F with no vertices). Nothing is silently truncated.
   - Predicates `RLe r F t m` / `RLeReal r F t B` ("every admissible G has ≤ m / ≤ B vertices").
     `R_le_iff : R r F t ≤ m ↔ RLe r F t m` and `rLeReal_iff` (via ⌊B⌋₊) are proved.
   The main statement uses the predicate, so it can't be satisfied by an infinite-R loophole.
6. **o(·).** "R_{r,F}(t) ≤ 2^{o(t^{r−1})}" is formalized as: ∀ ε > 0, ∃ t₀, ∀ t ≥ t₀,
   R_{r,F}(t) ≤ 2^{ε·t^{r−1}} (`ASTQuestion_r`). Justification: 2^{g(t)} with g = o(t^{r−1}) is the
   standard reading. The base doesn't matter (natural log vs log₂ only rescales ε). This is proved
   equivalent (`ASTQuestion_r_iff_littleO`) to the literal Mathlib little-o form
   `∃ g, g =o[atTop] (t ↦ t^{r−1}) ∧ ∀ᶠ t, R_{r,F}(t) ≤ 2^{g t}` (`ASTQuestion_r_littleO`), and
   (`ASTQuestion_r_iff_ENat`) to the ℕ∞ form `ASTQuestion_r_ENat`. Only large t matters
   (asymptotic statement); the bound is not required for small t.
7. **Main def.** `ASTQuestion := ∀ r ≥ 4, ASTQuestion_r r`. Extra defs: `ASTQuestion_all`
   (∀ r ≥ 2), `ASTKnown_r3 := ASTQuestion_r 3` (the case the paper says [6,16] settled; stated, not
   proved), `Bound1 r` (cited (1)), `Bound2 r` (cited (2)); these are statements only.

## Ambiguities and resolutions

- *Number of vertices vs edges for "size".* Context (comparisons with 2^{Θ(t^{r−1})} from the
  density result; "r-graph on N = n^{c1 t} vertices ... Therefore R_{r,F+}(t) ≥ N") makes it the
  vertex count.
- *Is R finite?* For r ≥ 2, t ≥ 1 it is, by (1)/Ramsey, but this isn't proved here; the ℕ∞ /
  predicate encoding means the formal statement doesn't depend on it.
- *Degenerate inputs.* t = 0: every r-graph (r ≥ 1) contains K_{0,…,0}, so R = 0 (`R_zero`). F with
  0 vertices: every G contains it, R = 0. F with 1 vertex: only the empty-vertex G is F-free.
  All of these satisfy the bound trivially, as in the paper's informal setting ("fixed F"); they
  don't distort the question.
- *Range of t, constants.* t ranges over ℕ; "ignoring rounding" is irrelevant since the bound is
  real-valued and the comparison is `(n : ℝ) ≤ 2^{ε t^{r−1}}`.
- *Exponent r−1 is natural-number subtraction*; harmless since r ≥ 2 in all meaningful uses
  (r ≥ 4 in the main question).
- *"r-graph F" uniformity.* F is an r-graph (same uniformity as G), as in the paper.

## Non-vacuity checks (proved)

- `containsInduced_self`: induced containment is satisfiable, so induced F-freeness is a real
  restriction.
- `complete_containsKPartite_one`: the complete r-graph on r vertices contains K^{(r)}_{1,…,1};
  `empty_not_containsKPartite`: the empty r-graph contains no K^{(r)}_{t,…,t} for t ≥ 1.
- `admissible_fin_one`, `one_le_R`: for r ≥ 2, t ≥ 1, |V(F)| ≥ 2, an admissible graph exists, and
  R_{r,F}(t) ≥ 1.
- `not_rLeReal_of_lt_one`: the bound predicate genuinely fails for B < 1, so `RLeReal` isn't
  trivially true.
- `R_zero`, `compl_compl`, `containsInduced_compl`.

Build: `lake build` succeeds; no `sorry`; the key lemmas use only `propext`, `Classical.choice` and
`Quot.sound`.
