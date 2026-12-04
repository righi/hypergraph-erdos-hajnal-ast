# P1Lean: formal statements vs. the paper

Source: the formalization was written from a development draft of the paper (draft v3, 2 December 2026). Section
numbers (§) in the tables below refer to that draft; result names (Theorem 1, Corollaries 2–3, Lemma 6.1, Theorems
B, C and D, Corollary D′) and the formulas agree with the paper `paper/entropy-defect-blowup-AST.tex`. Theorem D,
part (D-v2), and Corollary D′ are documented in the section "Theorem D, part (D-v2), and Corollary D′" below,
with the paper's numbering.
Files: `P1Lean/Defs.lean` (definitions plus sanity `example`s), `P1Lean/Statements.lean` (11 statements, as
`Prop`-valued specifications `P1.Spec.*`, all proved in `Final.lean`) and
`P1Lean/Supplementary/TheoremBStatement.lean` (the 2 statements of the supplementary Theorem B, as `Prop`-valued
definitions `P1.Unproved.*`, **not proved**), and `P1Lean/StatementsV2.lean` (6 statements of Theorem D, part
(D-v2), and Corollary D′, all proved in `FinalV2.lean`). There is no `sorry` anywhere in the library.
Everything lives in namespace `P1`.

**Mechanism.** A specification is a definition `def Spec.X : Prop := ∀ (binders), conclusion` whose binders,
hypotheses and conclusion are exactly those of the paper's statement (universe-polymorphic, `Type u`, where the
statement quantifies over an ambient type). `Final.lean` proves it by `theorem X_final : Spec.X := ...`, whose declared
type is the specification constant itself. The kernel checks the proof against the specification, so the paper only
needs to be compared with `Statements.lean` and `Defs.lean`.

## Global conventions

| Paper | Lean | Notes |
|---|---|---|
| "Logarithms are base 2 unless written ln" (§0.5) | `Real.logb 2` everywhere | §1, §3, §5 and §6 contain no `ln`, so every `log` is base 2. `e` is `Real.exp 1`. |
| h(x) = −x log x − (1−x) log(1−x), h(0)=h(1)=0, in bits | `hb x := Real.binEntropy x / Real.log 2` | Mathlib's `binEntropy` is in nats (`p log p⁻¹ + (1−p) log (1−p)⁻¹`), so dividing by ln 2 gives bits. The sanity check `hb (1/2) = 1` is proved. |
| Vertex sets V_1,…,V_k, disjoint | `V : Fin k → Finset α`, `PairwiseDisjointClasses V` | `α` is an arbitrary ambient type with `DecidableEq`. Sizes are given as separate hypotheses (`∀ i, (V i).card = N`). |
| Integer parameters k, t, N, n, f, r | `ℕ` | Real-valued hypotheses cast them to `ℝ`. |
| Powers such as (2t)^{k−1}, t^{r−1} | `Monoid.npow` with ℕ exponent `k - 1` | Truncated subtraction does no harm here because k ≥ 2 (or r ≥ 2) is always assumed. |
| Real powers (log N)^{1/(k−1)}, (log n)^b, (t+1)^{r−1−c} | `Real.rpow` | Bases are ≥ 0 in every relevant range. |

## Definitions (`Defs.lean`)

| Lean | Paper | Modelling choice and justification |
|---|---|---|
| `IsTransversal V s` | "(k−1)-sets with at most one vertex in each V_i" (§1) | `s ⊆ ⋃ V_i` and `|s ∩ V_i| ≤ 1`. The paper leaves "⊆ ⋃V_i" implicit; we make it explicit. |
| `IsPartiteGraph k V P` | k-partite (k−1)-graph P on (V_1,…,V_k) | `P : Finset (Finset α)`; every member has card k−1 and is transversal. |
| `simplices V P : Finset (Fin k → α)` | Σ(P): tuples v ∈ V_1×⋯×V_k with {v_ℓ : ℓ≠i} ∈ P for all i | Literal: `piFinset V` filtered by `∀ i, (univ.erase i).image v ∈ P`. Tuples, as in the paper. |
| `sigmaDens V P N` | σ′ = \|Σ\|/N^k | literal |
| `etaDefect V P G` | η′ = 1 − \|G\|/\|Σ\| | literal. When Σ = ∅, Lean's division gives η′ = 1, but every statement assumes \|Σ\| > 0. |
| `PartiteContainsK V G t` | "U_i ⊆ V_i, \|U_i\| = t, U_1×⋯×U_k ⊆ G" (§1) | literal (`Fintype.piFinset U ⊆ G`) |
| `IsUniform r H` | H is an r-graph | `H : Finset (Finset α)` with every edge of card r |
| `compl r H` | H̄, the complement within the r-subsets of V(H) | `univ.powersetCard r \ H`, with `α` a `Fintype` playing the role of V(H) |
| `IsInducedCopy r F H φ`, `HasInducedCopy` | induced copy of F: "injective map i ↦ x_i with x(e) ∈ H iff e ∈ E(F), for every k-set e ⊆ [f]" (end of proof of 6.1) | `φ : Fin f ↪ α` and `∀ e, e.card = r → (e ∈ F ↔ e.map φ ∈ H)`. A labelled induced copy is exactly such a φ. |
| `ContainsK r t H` | H ⊇ K^{(r)}(t,…,t), as a subgraph, not necessarily induced (§0.1, §6.2) | There are pairwise disjoint `U : Fin r → Finset α`, each of card t, with `univ.image u ∈ H` for every `u ∈ piFinset U`, i.e. every transversal r-set is an edge. Disjointness is required, as in K_{t,…,t}. |
| `IsDense k ε ρ H` | k-(ε,ρ)-dense (§6 Definition) | Quantifies over **all** pairwise disjoint `V : Fin k → Finset α` (any sizes, empty allowed) and **all** `P` with `IsPartiteGraph k V P` and `ε·n^k ≤ \|Σ(P)\|`, where `n = Fintype.card α = \|V(H)\|`. Conclusion: `ρ·\|Σ(P)\| ≤ #{v ∈ Σ(P) : {v_1,…,v_k} ∈ H}`, with the set written `univ.image v`. Literal. |
| `RamseyWitness r F t n` | "some induced-F-free r-graph on n vertices has neither G nor Ḡ ⊇ K^{(r)}_{t,…,t}" | Vertex set `Fin n`. This loses nothing, because all notions are invariant under relabelling. |
| `ramseyR r F t := sSup {n \| RamseyWitness r F t n}` | R_{r,F}(t) = largest such n | **Caution:** in ℕ, `sSup` of an unbounded set is 0. Every statement about `ramseyR` therefore also asserts `BddAbove` of the witness set, and the primary statements avoid `ramseyR` altogether (see below). |
| `betaB k K := sSup {x ∈ [0,1/2] : hb x ≤ 2^{−(2k+3)} K^{−(k−1)}}` (in `Supplementary/TheoremBStatement.lean`) | β(k,K) = max{…} (Theorem B) | The set contains 0, is bounded by 1/2, and is closed (h is continuous), so the sup is the max. The specification `Unproved.betaB_spec` (**not proved**) records 0 < β ≤ 1/2 and h(β) ≤ bound, which would rule out a junk value. |
| `expB r M`, `saveC r M` (in `Statements.lean`) | b = 1/(r−1) + 1/(4M(r−1)²), c = (r−1)/(4M(r−1)+1) | literal |

### Sanity `example`s (all proved, in `Defs.lean`)

1. `hb (1/2) = 1`, so `hb` really is in bits.
2. `PartiteContainsK V (piFinset V) t` whenever `t ≤ |V_i|` for all i: the complete k-partite k-graph contains K(t,…,t).
3. `¬ PartiteContainsK V ∅ 1`, so the conclusion of Theorems 1/B and Corollaries 2/3 is not trivially true.
4. `¬ ContainsK r t ∅` for t ≥ 1, so the conclusion of Theorem D is not trivially true.
5. The empty 2-graph on `Fin 2` is **not** 2-(1/4, ρ)-dense for any ρ > 0. So density has content and is not vacuously true.
6. The complete k-graph `univ.powersetCard k` **is** k-(ε,ρ)-dense for every ε and every ρ ≤ 1. So density is satisfiable and not vacuously false. This also checks that simplices of disjoint classes are genuine k-sets.
7. `RamseyWitness r F t n` holds whenever `1 ≤ r` and `n < min(t, f)`. So the witness predicate is not empty by definition, and the bounds on `RamseyWitness` sizes in Theorems C/D have content.

## Statements (`Statements.lean`, and `Supplementary/TheoremBStatement.lean` for Theorem B)

Every row except the two `Unproved.*` rows is proved by the `*_final` theorem of the same name in `Final.lean`
(`Spec.X` is proved by `X_final`).

| Lean | Paper | Hypotheses, exactly as formalised | Deviations, and why they are harmless |
|---|---|---|---|
| `Spec.hb_le` | (1.1): h(η) ≤ η log(e/η) for 0 < η ≤ 1 | literal | none |
| `Spec.theorem1` | **Theorem 1** (§3) | k ≥ 2; V disjoint, each of card N; `IsPartiteGraph k V P`; σ′ > 0; G ⊆ Σ; G ≠ ∅; 2 ≤ t ≤ N; `(k(2t)^{k−1}/σ′ + (2t)^k·hb η′)/(1−η′) ≤ t·log₂(N/(e t)) − log₂ k` | None. All of the paper's side conditions are kept. 1−η′ > 0 follows from G ≠ ∅. |
| `Spec.corollary2` | **Corollary 2** (§3) | k ≥ 2, k² ≤ N, 0 < σ ≤ σ′, η′ ≤ η ≤ 1/2, 2 ≤ t, t ≤ √N/e (in ℝ), `k(2t)^{k−1}/σ + (2t)^k·hb η ≤ (1/8)·t·log₂ N` | G ≠ ∅ is **dropped**, so this is slightly stronger. It follows from σ′ > 0 and η′ ≤ 1/2. This is the form Theorem D uses. |
| `Spec.corollary3` | **Corollary 3** (§3) | the same as Cor 2, but with the min-bound written as `2^{k+4}·hb η·t^{k−1} ≤ log₂ N` and `k·2^{k+3}·t^{k−2} ≤ σ·log₂ N` | These are equivalent to t ≤ (L/(2^{k+4}h))^{1/(k−1)} and t ≤ (σL/(k2^{k+3}))^{1/(k−2)} for t, L ≥ 0, but avoid division by h(η) = 0. With literal Lean division, x/0 = 0 would make the hypothesis **false**, a vacuity trap that this form avoids. At k = 2 the second condition is literally σL ≥ 64, the paper's replacement. σ ≤ σ′ is implicit in the paper and made explicit here. |
| `Unproved.betaB_spec` (**NOT PROVED**) | "β(k,K) = max{…}" | K > 0 | auxiliary: says the max exists and is positive |
| `Unproved.theoremB` (**NOT PROVED**) | **Theorem B** (§5) | k ≥ 2, K > 0, c ∈ (0,1]; ∃ N₀ ∀ N ≥ N₀ ∀ α V P G: V disjoint of card N, P k-partite, `c·N^k ≤ \|Σ\|`, G ⊆ Σ, `(1−β(k,K))\|Σ\| ≤ \|G\|` ⟹ `PartiteContainsK V G ⌈K·(log₂ N)^{1/(k−1)}⌉₊` | The order of quantifiers is faithful: β depends only on (k,K), and N₀ only on (k,K,c), being chosen before the ambient type, V, P and G. |
| `Spec.lemma61` | **Lemma 6.1**, existence | k ≥ 2, f ≥ 1, F k-uniform on Fin f, ρ ∈ (0,1/2], ε = ρ^{C(f,k)}·((2f)^f)⁻¹/4, H k-uniform on α with \|α\| ≥ 2f, `IsDense k ε ρ H` and `IsDense k ε ρ (compl k H)` ⟹ `HasInducedCopy k F H` | Uniformity of H is assumed ("H is a k-graph"). Density only looks at k-sets anyway. There is no other lower bound on n, as the paper stresses. |
| `Spec.lemma61_count` | Lemma 6.1, "in fact … at least (ρ^M/2)(n/(2f))^f labelled induced copies" | same | Copies are counted as `Set.ncard` of the embeddings φ with `IsInducedCopy`. This set is finite, so `ncard` is the true count. |
| `Spec.theoremD` | **Theorem D**, main part (§6.2) | r ≥ 2, f ≥ r, F r-uniform on Fin f; ∃ n₀ ∀ n ≥ n₀ ∀ H r-uniform on Fin n, H induced-F-free ⟹ `ContainsK r t H ∨ ContainsK r t (compl r H)` with `t = ⌊(log₂ n)^b⌋₊`, b = `expB r (C(f,r))` | Vertex set `Fin n` (WLOG). |
| `Spec.theoremD_ramsey` | Theorem D, consequence: log R_{r,F}(t) < (t+1)^{r−1−c} for t ≥ t₀ | ∃ t₀ ∀ t ≥ t₀ ∀ n, `RamseyWitness r F t n → log₂ n < (t+1)^{r−1−c}` | **Direction:** an upper bound on every witness size. Since R(t) is by definition the largest witness size, this is equivalent to log R(t) < …, and it also implies that R(t) is finite. It avoids the junk-value issue of `sSup`. |
| `Spec.theoremD_ramseyR` | the same, via `ramseyR` | ∃ t₀ ∀ t ≥ t₀: `BddAbove {n \| witness}` ∧ `log₂ (ramseyR r F t) < (t+1)^{r−1−c}` | `BddAbove` is included so that `ramseyR` is the true maximum, not 0. |
| `Spec.theoremC` | **Theorem C**: log R_{r,F}(t) = o(t^{r−1}), every r ≥ 2, every r-graph F | ∀ δ > 0 ∃ t₀ ∀ t ≥ t₀ ∀ n, `RamseyWitness r F t n → log₂ n ≤ δ·t^{r−1}` | Explicit ε–t₀ form, for any f, including f < r. Equivalent to the o(·) statement. |
| `Spec.theoremC_littleO` | the same, with filters | `(∀ᶠ t, BddAbove {witnesses}) ∧ (t ↦ log₂ ramseyR r F t) =o[atTop] (t ↦ t^{r−1})` | The `BddAbove` conjunct is essential: without it the `IsLittleO` claim could hold vacuously, because `sSup` of an unbounded subset of ℕ is 0. |

Not formalised: Theorem B′ (non-partite reformulation; not used downstream), and the intermediate results of §2 and Lemma 3.1 (proof internals, not main statements).

## Theorem D, part (D-v2), and Corollary D′ (`StatementsV2.lean`, `FinalV2.lean`)

Notation as in the paper: M = C(f,r) (`f.choose r`), K = r·2^{r+5}·(2f)^f, T(t) = t^{r−1−1/(M+1)}·(log₂ t)^{M/(M+1)};
an integer t is *admissible* if t ≥ 2 and t·log₂ t ≥ 2^{M+1}. Logarithms are `Real.logb 2`; t^{r−1−1/(M+1)},
(log₂ t)^{M/(M+1)} and t^{r−1−c} are `Real.rpow`; 2^{M+1} and (2f)^f are monoid powers. The definitions
`RamseyWitness`, `ramseyR`, `ContainsK`, `HasInducedCopy`, `compl` and `IsUniform` are the ones of `Defs.lean`
above, unchanged. Each `Spec.X` is proved by `X_final` in `FinalV2.lean`.

| Lean | Paper | Hypotheses, exactly as formalised | Deviations, and why they are harmless |
|---|---|---|---|
| `thrXv2 r f c` | x₀(F,c) of Corollary D′ | x₀ = (2/δ)·[log₂ K + (M/(M+1))·max(0, log₂(2M/(e·δ·(M+1)·ln 2)))], δ = 1/(M+1) − c | literal |
| `Spec.theoremDv2` | **Theorem D, part (D-v2)**, main part | r ≥ 2, f ≥ r, F r-uniform on Fin f, t admissible, `K·T(t) ≤ log₂ n`, H r-uniform on Fin n, induced-F-free ⟹ `ContainsK r t H ∨ ContainsK r t (compl r H)` | Vertex set `Fin n` (WLOG), as for (D-v1). |
| `Spec.theoremDv2_ramsey` | (D-v2), consequence: every witness size n has log n < K·T(t) | same r, f, F, t; `RamseyWitness r F t n → log₂ n < K·T(t)` | Upper bound on every witness size, as for (D-v1); equivalent to log R < K·T(t) and implies finiteness. |
| `Spec.theoremDv2_ramseyR` | (D-v2): R_{r,F}(t) finite and log R_{r,F}(t) < K·T(t) | same; `BddAbove {n \| witness} ∧ log₂ (ramseyR r F t) < K·T(t)` | `BddAbove` included, so `ramseyR` is the true maximum. |
| `Spec.theoremDv2_power` | **Corollary D′** with t₀(F,c) = max(2^{x₀}, t₁) | c < 1/(M+1), t admissible, `2^{x₀} ≤ t`; `RamseyWitness r F t n → log₂ n < t^{r−1−c}` | "t admissible and t ≥ 2^{x₀}" is exactly t ≥ t₀(F,c), because admissibility is upward closed (`P1.admissible_mono`, proved). |
| `Spec.theoremDv2_power_nat` | Corollary D′, single integer threshold | c < 1/(M+1), `max ⌈2^{x₀}⌉ (2^{M+1}) ≤ t` | **Weaker** than the paper: 2^{M+1} (which is admissible) replaces the least admissible t₁. Only this form states an integer threshold. |
| `Spec.theoremDv2_power_ramseyR` | Corollary D′, `∃ t₀` form (shape of (D-v1)'s `theoremD_ramsey`) | c < 1/(M+1); ∃ t₀ ∀ t ≥ t₀: `BddAbove` ∧ `log₂ (ramseyR r F t) < t^{r−1−c}` | States only existence of t₀; the proof uses the integer threshold above as the witness. |

Corollary D′ uses t^{r−1−c}, as in the paper; part (D-v1) uses (t+1)^{r−1−c}. `saveC_lt_v2_range` (in
`BridgeV2.lean`) proves that the saving c = (r−1)/(4M(r−1)+1) of (D-v1) is less than 1/(M+1).

**Self-contained forms** (`BridgeV2.lean`). `amir_shapira_tyomkyn_explicit_v2` (the bound of (D-v2)) and
`amir_shapira_tyomkyn_quantitative_v2` (Corollary D′, `∃ t₀` form) are stated, like `amir_shapira_tyomkyn_question`,
using only Lean core and Mathlib notions: an injective embedding `Fin f ↪ Fin n` for induced copies, pairwise
disjoint parts of size t with every transversal r-set an edge for K^{(r)}(t,…,t), and the complement taken in
`powersetCard r univ`.

**Second statement and equivalence** (`IndependentV2/Statement.lean`, `BridgeV2.lean`). `ASTv2Indep.TheoremDv2`
and `ASTv2Indep.TheoremDv2R` restate (D-v2) in Mathlib-only terms with deliberately different modelling choices:
r-graphs are `Set (Finset V)` on **any** finite type V with |V| = n; induced copies are injective functions
`Fin f → V` with images by `Finset.image`; "contains K^{(r)}(t,…,t)" is a subgraph embedding
`φ : Fin r × Fin t → V` with every transversal an edge; R is the `sSup` of witness orders. `witness_iff` proves
that this witness notion coincides with `P1.RamseyWitness`, and `indep_iff_spec` / `indepR_iff_specR` prove
`ASTv2Indep.TheoremDv2 ↔ P1.Spec.theoremDv2_ramsey` and `ASTv2Indep.TheoremDv2R ↔ P1.Spec.theoremDv2_ramseyR`.
Sanity examples in that file show the definitions are not vacuous.

**Why the (D-v2) statements are not vacuous.** t = 2^{M+1} is admissible, so admissible t exist for every (r,f);
the witness set is nonempty (sanity check 7); and the conclusion `ContainsK r t _` with t ≥ 2 is non-trivial
(sanity check 4). In `Spec.theoremDv2` the hypothesis `K·T(t) ≤ log₂ n` is satisfiable by taking n large.

**Not formalised:** Proposition 7.3 of the paper (the limit of the parameter optimisation, for this proof route
only) and the variant constant in Remark 7.2. Both are proved on paper only.

## Deviations summary

- **Tuples vs. sets.** Simplices and G are sets of tuples `Fin k → α`, as in §1 ("transversal k-tuples are identified with k-sets"). The hypergraph side (H, F, `ContainsK`) uses genuine sets. The bridge in `IsDense` is `univ.image v ∈ H`, exactly the paper's "{v_1,…,v_k} ∈ H". With disjoint classes, the tuple ↦ set map is injective on V_1×⋯×V_k, which sanity check 6 exercises.
- **P need not be "spanning".** The transversality requirement on P only removes sets that cannot be faces of any simplex, so Σ(P) is unaffected. We keep the requirement anyway, to be faithful.
- **Ordered classes.** The classes are indexed by `Fin k`, as in the paper (V_1,…,V_k ordered).
- **Strengthenings:** Cor 2 drops G ≠ ∅, which is derivable. Cor 3's min-bounds use a division-free form that is equivalent where the paper's expression makes sense and correct (no constraint) when h(η) = 0. Theorem B is stated for an arbitrary ambient type.
- **Explicit side conditions** that the paper leaves implicit: σ ≤ σ′ in Cor 3; ⊆ ⋃V_i in transversality; uniformity of H in Lemma 6.1.
- **R_{r,F}(t)** is never used without a finiteness assertion. The primary forms quantify over witnesses.

## Why each statement is not vacuous

- **Theorem 1.** The hypotheses are satisfiable. Take G = Σ = V_1×⋯×V_k (complete P, so σ′ = 1, η′ = 0, h(0) = 0). The inequality then reads k(2t)^{k−1} ≤ t log₂(N/(et)) − log₂ k, which holds for fixed k and t once N is large. Example: k = 2, t = 2 needs 8 ≤ 2 log₂(N/(2e)) − 1, i.e. N ≥ 2e·2^{4.5} ≈ 123. The conclusion is not trivial (sanity check 3: the empty G fails it). The hypothesis can never force t > N, since t ≤ N is assumed.
- **Corollary 2/3.** Satisfiable in the same way: σ = σ′ = 1, η = 0, N large, t = 2. Same non-trivial conclusion.
- **Theorem B.** The hypotheses are satisfied by complete P and G = Σ for every N ≥ N₀, and the required t = ⌈K (log N)^{1/(k−1)}⌉ ≥ 1 grows, so the conclusion is strong. N₀ cannot depend on V, P, G, which makes the statement uniform.
- **Lemma 6.1.** The hypotheses are satisfiable. Fix ρ ≤ 1/4. A uniformly random k-graph on n vertices is, with high probability, k-(ε,ρ)-dense together with its complement once n is large. A fixed polyad with ≥ εn^k simplices fails with probability exp(−Ω(εn^k)), while there are only k^n·2^{O(n^{k−1})} choices of (V,P). Distinct simplices give distinct k-sets, so the events are independent. The paper notes that density cannot hold when εn^k < 1, so the hypothesis is only satisfiable for large n. That is the honest content, not a modelling artefact. Sanity checks 5 and 6 show density is neither trivially true nor trivially false. The conclusion is not trivial: the complete graph (which is dense) has no induced copy of an F with a non-edge, and indeed its complement is not dense.
- **Theorem D.** For every n there are induced-F-free r-graphs: the empty graph if F has an edge, the complete graph if F has a non-edge, and at least one of these applies since f ≥ r. For n ≥ n₀, t = ⌊(log₂ n)^b⌋ ≥ 2 and `ContainsK` with t ≥ 1 is non-trivial (sanity check 4). The disjunction H / H̄ is essential: if F has an edge, the empty H is induced-F-free and contains no K(t), so the conclusion has to be allowed to fall on H̄.
- **Theorems C/D (Ramsey forms).** The witness set is nonempty (sanity check 7, e.g. n = 0 and n < min(t,f)). The bound is an upper bound on all witness sizes, the correct direction for "R(t) ≤ 2^{…}". `ramseyR` appears only together with `BddAbove`, so the sSup-junk loophole is closed.

## Build status

`lake build`: **Build completed successfully (18335 jobs).** There are 0 `declaration uses 'sorry'` warnings, and no
file uses `sorry`. The remaining diagnostics are Mathlib's "consider adding `module`" import notices,
pre-existing linter and deprecation warnings in `Lemma61.lean`, and the `#print axioms` output of `Final.lean`,
`AST.lean`, `FinalV2.lean` and `BridgeV2.lean`. Each of the 17 `*_final` theorems (11 in `Final.lean`, 6 in
`FinalV2.lean`) depends only on `[propext, Classical.choice, Quot.sound]`.
