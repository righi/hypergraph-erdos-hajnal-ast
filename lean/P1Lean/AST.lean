import P1Lean.Final
import P1Lean.Independent.A
import P1Lean.Independent.B

/-!
# Statement-fidelity bridge: the Amir–Shapira–Tyomkyn question

arXiv:1805.07781, end of §1.2: "The most natural question is if one can extend the results of
[6, 16] by showing that `R_{r,F}(t) ≤ 2^{o(t^{r−1})}` for every `r ≥ 4`."

Two independent formalizations of this question (written from the paper alone, without seeing
`P1Lean`) are imported verbatim, up to namespace, as `ASTA` (`Independent/A.lean`) and `ASTB`
(`Independent/B.lean`). In this file we

* prove that their notions of witness / admissible graph coincide with our `P1.RamseyWitness`
  (both directions), and
* derive both of their formal questions from the proved `P1.theoremC_final`, for every `r ≥ 2`
  (the headline is `r ≥ 4`),
* state and prove two self-contained top-level theorems, `amir_shapira_tyomkyn_question` and
  `amir_shapira_tyomkyn_quantitative`, whose statements use only plain Mathlib notions.

Only the `*_final` theorems of `Final.lean` are used. The only item used directly from
`Statements.lean` is the definition `saveC` (it occurs in the specification `P1.Spec.theoremD_ramsey`,
the type of `theoremD_ramsey_final`). The library contains no `sorry`.
-/

open Finset Filter Asymptotics

namespace P1.ASTBridge

/-! ## Generic conversions -/

/-- The edges of a `Set`-based hypergraph on a finite vertex type, as a `Finset`. -/
noncomputable def edgeFinset {V : Type*} [Fintype V] (E : Set (Finset V)) : Finset (Finset V) := by
  classical exact univ.filter (· ∈ E)

@[simp] lemma mem_edgeFinset {V : Type*} [Fintype V] (E : Set (Finset V)) (e : Finset V) :
    e ∈ edgeFinset E ↔ e ∈ E := by
  classical
  simp [edgeFinset]

@[simp] lemma edgeFinset_coe {V : Type*} [Fintype V] (S : Finset (Finset V)) :
    edgeFinset (S : Set (Finset V)) = S := by
  ext e; simp

/-- `ContainsK` with the transversal condition written out (no `piFinset`). -/
lemma containsK_iff {α : Type*} [DecidableEq α] (r t : ℕ) (H : Finset (Finset α)) :
    ContainsK r t H ↔ ∃ U : Fin r → Finset α, (Pairwise fun i j => Disjoint (U i) (U j)) ∧
      (∀ i, (U i).card = t) ∧ ∀ u : Fin r → α, (∀ i, u i ∈ U i) → univ.image u ∈ H := by
  unfold ContainsK PairwiseDisjointClasses
  simp only [Fintype.mem_piFinset]

/-- Our `RamseyWitness` accepts a non-uniform `F`, but only the `r`-sets of `F` matter: it is the
same as for the `r`-uniform part `F.filter (·.card = r)`. (A and B can only express uniform `F`.) -/
theorem ramseyWitness_filter (r : ℕ) {f : ℕ} (F : Finset (Finset (Fin f))) (t n : ℕ) :
    RamseyWitness r F t n ↔ RamseyWitness r (F.filter (·.card = r)) t n := by
  have h : ∀ H : Finset (Finset (Fin n)),
      HasInducedCopy r F H ↔ HasInducedCopy r (F.filter (·.card = r)) H := fun H => by
    unfold HasInducedCopy IsInducedCopy
    refine exists_congr fun φ => forall_congr' fun e => imp_congr_right fun he => ?_
    simp [he]
  unfold RamseyWitness
  simp only [h]

lemma filter_uniform (r : ℕ) {f : ℕ} (F : Finset (Finset (Fin f))) :
    IsUniform r (F.filter (·.card = r)) := fun _ he => (Finset.mem_filter.1 he).2

/-! ## Bridge to formalization A (`ASTA`) -/

section A

/-- Our r-uniform `Finset` hypergraph as an `ASTA.UHypergraph`. -/
def toA {r : ℕ} {V : Type*} (S : Finset (Finset V)) (hS : IsUniform r S) :
    ASTA.UHypergraph r V :=
  ⟨(S : Set (Finset V)), hS⟩

lemma edgeFinset_uniformA {r : ℕ} {V : Type*} [Fintype V] (G : ASTA.UHypergraph r V) :
    IsUniform r (edgeFinset G.edges) := fun e he =>
  G.card_edge e ((mem_edgeFinset _ _).1 he)

lemma edgeFinset_complA {r n : ℕ} (G : ASTA.UHypergraph r (Fin n)) :
    edgeFinset G.compl.edges = compl r (edgeFinset G.edges) := by
  ext e
  simp [compl, ASTA.UHypergraph.compl, mem_powersetCard]

/-- **Containment of `K^{(r)}_{t,…,t}`**: A's embedding of `completePartite r t` is equivalent to
our disjoint-parts `ContainsK` (both directions). -/
theorem containsA_iff_containsK {r t n : ℕ} (G : ASTA.UHypergraph r (Fin n)) :
    G.Contains (ASTA.completePartite r t) ↔ ContainsK r t (edgeFinset G.edges) := by
  rw [containsK_iff]
  constructor
  · rintro ⟨φ, hφ⟩
    refine ⟨fun i => univ.image fun j : Fin t => φ (i, j), ?_, ?_, ?_⟩
    · intro i j hij
      refine Finset.disjoint_left.2 fun x hxi hxj => ?_
      obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hxi
      obtain ⟨b, -, hb⟩ := Finset.mem_image.1 hxj
      exact hij (congrArg Prod.fst (φ.injective hb)).symm
    · intro i
      rw [Finset.card_image_of_injective _ (fun a b h => by
        simpa using φ.injective h), card_univ, Fintype.card_fin]
    · intro u hu
      have : ∀ i, ∃ j, φ (i, j) = u i := fun i => by
        simpa using hu i
      choose g hg using this
      have hu' : u = fun i => φ (i, g i) := funext fun i => (hg i).symm
      subst hu'
      have := hφ _ ⟨g, rfl⟩
      rw [mem_edgeFinset]
      rwa [Finset.map_eq_image, Finset.image_image] at this
  · rintro ⟨U, hdisj, hcard, hu⟩
    let ψ : Fin r × Fin t → Fin n := fun p => (U p.1).orderEmbOfFin (hcard p.1) p.2
    have hmem : ∀ p, ψ p ∈ U p.1 := fun p => Finset.orderEmbOfFin_mem _ _ _
    have hinj : Function.Injective ψ := by
      rintro ⟨i, a⟩ ⟨j, b⟩ h
      by_cases hij : i = j
      · subst hij
        have : a = b := ((U i).orderEmbOfFin (hcard i)).injective h
        rw [this]
      · exact absurd (h ▸ hmem (i, a)) (Finset.disjoint_left.1 (hdisj hij) |>.mt
          (not_not.2 (hmem (j, b))) |> fun h' => by simpa using h')
    refine ⟨⟨ψ, hinj⟩, ?_⟩
    rintro e ⟨g, rfl⟩
    have := hu (fun i => ψ (i, g i)) (fun i => hmem (i, g i))
    rw [mem_edgeFinset] at this
    rw [Finset.map_eq_image, Finset.image_image]
    exact this

/-- Induced containment: A's `InducedContains` (over `r`-sets) is our `HasInducedCopy`. -/
theorem inducedA_iff {r k n : ℕ} (G : ASTA.UHypergraph r (Fin n))
    (F : ASTA.UHypergraph r (Fin k)) :
    G.InducedContains F ↔ HasInducedCopy r (edgeFinset F.edges) (edgeFinset G.edges) := by
  unfold ASTA.UHypergraph.InducedContains HasInducedCopy IsInducedCopy
  simp only [mem_edgeFinset]

/-- **A's witness predicate = ours** (for A's `F`, converted to a `Finset`). -/
theorem isWitnessA_iff (r : ℕ) {k : ℕ} (F : ASTA.UHypergraph r (Fin k)) (t n : ℕ) :
    ASTA.IsWitness r F t n ↔ RamseyWitness r (edgeFinset F.edges) t n := by
  constructor
  · rintro ⟨G, h1, h2, h3⟩
    refine ⟨edgeFinset G.edges, edgeFinset_uniformA G, (inducedA_iff G F).not.1 h1,
      (containsA_iff_containsK G).not.1 h2, ?_⟩
    rw [← edgeFinset_complA]
    exact (containsA_iff_containsK G.compl).not.1 h3
  · rintro ⟨H, hH, h1, h2, h3⟩
    refine ⟨toA H hH, ?_, ?_, ?_⟩
    · rw [inducedA_iff]; simpa [toA] using h1
    · rw [containsA_iff_containsK]; simpa [toA] using h2
    · rw [containsA_iff_containsK, edgeFinset_complA]; simpa [toA] using h3

/-- **Our witness predicate = A's** (for our uniform `F`, converted to an `ASTA.UHypergraph`). -/
theorem ramseyWitness_iff_isWitnessA (r : ℕ) {f : ℕ} (F : Finset (Finset (Fin f)))
    (hF : IsUniform r F) (t n : ℕ) :
    RamseyWitness r F t n ↔ ASTA.IsWitness r (toA F hF) t n := by
  rw [isWitnessA_iff]; simp [toA]

/-- A's `R` (an `sSup` in `ℕ`) is literally our `ramseyR` (same junk value `0` if unbounded). -/
theorem RA_eq_ramseyR (r : ℕ) {k : ℕ} (F : ASTA.UHypergraph r (Fin k)) (t : ℕ) :
    ASTA.R r F t = ramseyR r (edgeFinset F.edges) t := by
  unfold ASTA.R ramseyR
  congr 1
  ext n
  exact isWitnessA_iff r F t n

theorem RFiniteA_iff (r : ℕ) {k : ℕ} (F : ASTA.UHypergraph r (Fin k)) (t : ℕ) :
    ASTA.RFinite r F t ↔ BddAbove {n | RamseyWitness r (edgeFinset F.edges) t n} := by
  unfold ASTA.RFinite
  have : {n | ASTA.IsWitness r F t n} = {n | RamseyWitness r (edgeFinset F.edges) t n} :=
    Set.ext fun n => isWitnessA_iff r F t n
  rw [this]

end A

/-! ## Bridge to formalization B (`ASTB`) -/

section B

/-- Our r-uniform `Finset` hypergraph as an `ASTB.UHypergraph`. -/
def toB {r : ℕ} {V : Type*} (S : Finset (Finset V)) (hS : IsUniform r S) :
    ASTB.UHypergraph r V :=
  ⟨(S : Set (Finset V)), hS⟩

lemma edgeFinset_uniformB {r : ℕ} {V : Type*} [Fintype V] (G : ASTB.UHypergraph r V) :
    IsUniform r (edgeFinset G.edges) := fun e he =>
  G.card_eq e ((mem_edgeFinset _ _).1 he)

lemma edgeFinset_complB {r n : ℕ} (G : ASTB.UHypergraph r (Fin n)) :
    edgeFinset G.compl.edges = compl r (edgeFinset G.edges) := by
  ext e
  simp [compl, ASTB.UHypergraph.compl, mem_powersetCard]

/-- **Containment of `K^{(r)}_{t,…,t}`**: B's `ContainsKPartite` is our `ContainsK`. -/
theorem containsKPartiteB_iff {r t n : ℕ} (G : ASTB.UHypergraph r (Fin n)) :
    G.ContainsKPartite t ↔ ContainsK r t (edgeFinset G.edges) := by
  rw [containsK_iff]
  unfold ASTB.UHypergraph.ContainsKPartite
  simp only [mem_edgeFinset]
  constructor
  · rintro ⟨Q, h1, h2, h3⟩; exact ⟨Q, h2, h1, h3⟩
  · rintro ⟨Q, h1, h2, h3⟩; exact ⟨Q, h2, h1, h3⟩

/-- **Induced containment**: B quantifies over *all* finsets `e`, we over `r`-sets only. Equivalent
because both `F` and `G` are `r`-uniform (non-`r`-sets are non-edges on both sides). -/
theorem inducedB_iff {r k n : ℕ} (G : ASTB.UHypergraph r (Fin n))
    (F : ASTB.UHypergraph r (Fin k)) :
    G.ContainsInduced F ↔ HasInducedCopy r (edgeFinset F.edges) (edgeFinset G.edges) := by
  unfold ASTB.UHypergraph.ContainsInduced HasInducedCopy IsInducedCopy
  simp only [mem_edgeFinset]
  constructor
  · rintro ⟨φ, h⟩; exact ⟨φ, fun e _ => h e⟩
  · rintro ⟨φ, h⟩
    refine ⟨φ, fun e => ?_⟩
    by_cases he : e.card = r
    · exact h e he
    · constructor
      · intro h'; exact absurd (F.card_eq e h') he
      · intro h'; exact absurd (by simpa using G.card_eq _ h') he

theorem admissibleB_iff {r k n : ℕ} (F : ASTB.UHypergraph r (Fin k)) (t : ℕ)
    (G : ASTB.UHypergraph r (Fin n)) :
    ASTB.Admissible F t G ↔ ¬ HasInducedCopy r (edgeFinset F.edges) (edgeFinset G.edges) ∧
      ¬ ContainsK r t (edgeFinset G.edges) ∧ ¬ ContainsK r t (compl r (edgeFinset G.edges)) := by
  unfold ASTB.Admissible ASTB.UHypergraph.InducedFree
  rw [inducedB_iff, containsKPartiteB_iff, containsKPartiteB_iff, edgeFinset_complB]

/-- **B's admissibility = our witness predicate** (for B's `F`, converted to a `Finset`). -/
theorem exists_admissibleB_iff (r : ℕ) {k : ℕ} (F : ASTB.UHypergraph r (Fin k)) (t n : ℕ) :
    (∃ G : ASTB.UHypergraph r (Fin n), ASTB.Admissible F t G) ↔
      RamseyWitness r (edgeFinset F.edges) t n := by
  constructor
  · rintro ⟨G, hG⟩
    exact ⟨edgeFinset G.edges, edgeFinset_uniformB G, (admissibleB_iff F t G).1 hG⟩
  · rintro ⟨H, hH, h⟩
    refine ⟨toB H hH, (admissibleB_iff F t _).2 ?_⟩
    simpa [toB] using h

/-- **Our witness predicate = B's admissibility** (for our uniform `F`). -/
theorem ramseyWitness_iff_exists_admissibleB (r : ℕ) {f : ℕ} (F : Finset (Finset (Fin f)))
    (hF : IsUniform r F) (t n : ℕ) :
    RamseyWitness r F t n ↔ ∃ G : ASTB.UHypergraph r (Fin n), ASTB.Admissible (toB F hF) t G := by
  rw [exists_admissibleB_iff]; simp [toB]

/-- B's `RLeReal` is "every witness of ours has `≤ B` vertices". -/
theorem rLeRealB_iff (r : ℕ) {k : ℕ} (F : ASTB.UHypergraph r (Fin k)) (t : ℕ) (B : ℝ) :
    ASTB.RLeReal r F t B ↔ ∀ n, RamseyWitness r (edgeFinset F.edges) t n → (n : ℝ) ≤ B := by
  unfold ASTB.RLeReal
  constructor
  · intro h n hn
    obtain ⟨G, hG⟩ := (exists_admissibleB_iff r F t n).2 hn
    exact h n G hG
  · intro h n G hG
    exact h n ((exists_admissibleB_iff r F t n).1 ⟨G, hG⟩)

/-- B's `ℕ∞`-valued `R` equals our `ramseyR` whenever the witness set is bounded. (If it is
unbounded, B's `R` is `⊤` while `ramseyR` is the junk value `0`: see `RB_eq_top_iff`.) -/
theorem RB_eq_ramseyR (r : ℕ) {k : ℕ} (F : ASTB.UHypergraph r (Fin k)) (t : ℕ)
    (hb : BddAbove {n | RamseyWitness r (edgeFinset F.edges) t n}) :
    ASTB.R r F t = (ramseyR r (edgeFinset F.edges) t : ℕ∞) := by
  unfold ASTB.R ramseyR
  apply le_antisymm
  · refine iSup₂_le fun n hn => ?_
    exact_mod_cast le_csSup hb ((exists_admissibleB_iff r F t n).1 hn)
  · rcases Set.eq_empty_or_nonempty {n | RamseyWitness r (edgeFinset F.edges) t n} with he | hne
    · rw [he, csSup_empty]; simp
    · have hm := Nat.sSup_mem hne hb
      exact le_iSup₂_of_le (f := fun (n : ℕ) (_ : ∃ G : ASTB.UHypergraph r (Fin n),
        ASTB.Admissible F t G) => (n : ℕ∞)) _ ((exists_admissibleB_iff r F t _).2 hm) le_rfl

theorem RB_eq_top_iff (r : ℕ) {k : ℕ} (F : ASTB.UHypergraph r (Fin k)) (t : ℕ) :
    ASTB.R r F t = ⊤ ↔ ¬ BddAbove {n | RamseyWitness r (edgeFinset F.edges) t n} := by
  constructor
  · intro htop hb
    rw [RB_eq_ramseyR r F t hb] at htop
    exact ENat.natCast_ne_top _ htop
  · intro hnb
    unfold ASTB.R
    refine (ENat.eq_top_iff_forall_ge).2 fun m => ?_
    obtain ⟨n, hn, hmn⟩ := not_bddAbove_iff.1 hnb m
    exact le_iSup₂_of_le (f := fun (n : ℕ) (_ : ∃ G : ASTB.UHypergraph r (Fin n),
      ASTB.Admissible F t G) => (n : ℕ∞)) n ((exists_admissibleB_iff r F t n).2 hn)
      (by exact_mod_cast hmn.le)

end B

/-! ## A ↔ B directly -/

/-- A's and B's notions of an `r`-graph `F` correspond (same edge set), and their witness notions
agree. -/
theorem isWitnessA_iff_admissibleB (r : ℕ) {k : ℕ} (F : ASTA.UHypergraph r (Fin k)) (t n : ℕ) :
    ASTA.IsWitness r F t n ↔
      ∃ G : ASTB.UHypergraph r (Fin n), ASTB.Admissible (⟨F.edges, F.card_edge⟩ : ASTB.UHypergraph r (Fin k)) t G := by
  rw [isWitnessA_iff, exists_admissibleB_iff]

/-! ## The bound from Theorem C -/

/-- Theorem C in the form "`n ≤ 2^{ε t^{r−1}}` for every witness". -/
theorem witness_le_two_rpow (r f : ℕ) (hr : 2 ≤ r) (F : Finset (Finset (Fin f)))
    (hF : IsUniform r F) (ε : ℝ) (hε : 0 < ε) :
    ∃ t₀ : ℕ, ∀ t, t₀ ≤ t → ∀ n, RamseyWitness r F t n →
      (n : ℝ) ≤ (2 : ℝ) ^ (ε * (t : ℝ) ^ (r - 1)) := by
  obtain ⟨t₀, h⟩ := theoremC_final r f hr F hF ε hε
  refine ⟨t₀, fun t ht n hn => ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · simp only [Nat.cast_zero]; positivity
  · have hlog := h t ht n hn
    have hn : (0 : ℝ) < n := by exact_mod_cast hpos
    calc (n : ℝ) = (2 : ℝ) ^ Real.logb 2 n := (Real.rpow_logb (by norm_num) (by norm_num) hn).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) hlog

end P1.ASTBridge

open P1 P1.ASTBridge

/-! ## Formalization A's question, proved -/

/-- A's question for every `r ≥ 2`. -/
theorem ASTA_question2 : ASTA.ASTQuestion2 := by
  intro r hr k F ε hε
  obtain ⟨t₀, h⟩ := witness_le_two_rpow r k hr (edgeFinset F.edges) (edgeFinset_uniformA F) ε hε
  exact ⟨t₀, fun t ht n hn => h t ht n ((isWitnessA_iff r F t n).1 hn)⟩

theorem ASTA_question3 : ASTA.ASTQuestion3 := ASTA_question2.toASTQuestion3

/-- **A's formal Amir–Shapira–Tyomkyn question (r ≥ 4), proved.** -/
theorem ASTA_question : ASTA.ASTQuestion := ASTA_question3.toASTQuestion

/-- A's `R`-based form (finiteness of `R` asserted), proved. -/
theorem ASTA_questionR : ASTA.ASTQuestionR := ASTA.ASTQuestion_iff_R.1 ASTA_question

/-! ## Formalization B's question, proved -/

theorem ASTB_question_r (r : ℕ) (hr : 2 ≤ r) : ASTB.ASTQuestion_r r := by
  intro k F ε hε
  obtain ⟨t₀, h⟩ := witness_le_two_rpow r k hr (edgeFinset F.edges) (edgeFinset_uniformB F) ε hε
  exact ⟨t₀, fun t ht => (rLeRealB_iff r F t _).2 (h t ht)⟩

/-- B's question for every `r ≥ 2`. -/
theorem ASTB_question_all : ASTB.ASTQuestion_all := ASTB_question_r

/-- **B's formal Amir–Shapira–Tyomkyn question (r ≥ 4), proved.** -/
theorem ASTB_question : ASTB.ASTQuestion := fun r hr => ASTB_question_r r (by omega)

theorem ASTB_question_r_ENat_of_two_le (r : ℕ) (hr : 2 ≤ r) : ASTB.ASTQuestion_r_ENat r :=
  (ASTB.ASTQuestion_r_iff_ENat r).1 (ASTB_question_r r hr)

theorem ASTB_question_r_littleO_of_two_le (r : ℕ) (hr : 2 ≤ r) : ASTB.ASTQuestion_r_littleO r :=
  (ASTB.ASTQuestion_r_iff_littleO r).1 (ASTB_question_r r hr)

theorem ASTB_question_r_ENat (r : ℕ) (hr : 4 ≤ r) : ASTB.ASTQuestion_r_ENat r :=
  ASTB_question_r_ENat_of_two_le r (by omega)

theorem ASTB_question_r_littleO (r : ℕ) (hr : 4 ≤ r) : ASTB.ASTQuestion_r_littleO r :=
  ASTB_question_r_littleO_of_two_le r (by omega)

/-! ## Self-contained top-level statements (no `P1`, `ASTA`, `ASTB` definitions in the types) -/

/-- **The Amir–Shapira–Tyomkyn question (arXiv:1805.07781, §1.2), answered affirmatively:**
`R_{r,F}(t) ≤ 2^{o(t^{r−1})}` for every `r ≥ 4` and every `r`-graph `F`.

Written out: for every `r ≥ 4`, every `r`-uniform `F` on `Fin f` and every `ε > 0` there is `t₀`
such that for all `t ≥ t₀`, every `r`-uniform `H` on `Fin n` which
(1) contains no induced copy of `F`,
(2) contains no `K^{(r)}_{t,…,t}` (pairwise disjoint parts `U 0, …, U (r−1)` of size exactly `t`
    with every transversal `r`-set an edge), and
(3) whose complement (within the `r`-subsets of `Fin n`) contains no `K^{(r)}_{t,…,t}`,
has `n ≤ 2^{ε t^{r−1}}`. -/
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
      (n : ℝ) ≤ (2 : ℝ) ^ (ε * (t : ℝ) ^ (r - 1)) := by
  intro r hr f F hF ε hε
  obtain ⟨t₀, h⟩ := witness_le_two_rpow r f (by omega) F hF ε hε
  refine ⟨t₀, fun t ht n H hH hind hK hKc => h t ht n ⟨H, hH, hind, ?_, ?_⟩⟩
  · rwa [containsK_iff]
  · rwa [containsK_iff]

/-- **Quantitative form (Theorem D):** for every `r ≥ 2` and every `r`-uniform `F` on `f ≥ r`
vertices, with the explicit power-saving constant `c = (r−1)/(4·C(f,r)·(r−1)+1) > 0`, every
witness `H` on `Fin n` (same three conditions as above) satisfies `log₂ n < (t+1)^{r−1−c}` for
all `t ≥ t₀`. -/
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
      Real.logb 2 n < ((t : ℝ) + 1) ^ ((r : ℝ) - 1 - c) := by
  intro r hr f hf F hF
  refine ⟨_, rfl, ?_, ?_⟩
  · have h1 : (1 : ℝ) ≤ (r : ℝ) - 1 := by
      have : (2 : ℝ) ≤ r := by exact_mod_cast hr
      linarith
    have h2 : 0 ≤ 4 * (f.choose r : ℝ) * ((r : ℝ) - 1) :=
      mul_nonneg (by positivity) (by linarith)
    exact div_pos (by linarith) (by linarith)
  · obtain ⟨t₀, h⟩ := theoremD_ramsey_final r f hr hf F hF
    refine ⟨t₀, fun t ht n H hH hind hK hKc => h t ht n ⟨H, hH, hind, ?_, ?_⟩⟩
    · rwa [containsK_iff]
    · rwa [containsK_iff]

/-- The power-saving constant is positive for every `r ≥ 2` and every `f` (stated separately). -/
theorem saveC_pos_of_two_le (r M : ℕ) (hr : 2 ≤ r) : 0 < saveC r M := by
  unfold saveC
  have h1 : (1 : ℝ) ≤ (r : ℝ) - 1 := by
    have : (2 : ℝ) ≤ r := by exact_mod_cast hr
    linarith
  have h2 : 0 ≤ 4 * (M : ℝ) * ((r : ℝ) - 1) := mul_nonneg (by positivity) (by linarith)
  exact div_pos (by linarith) (by linarith)

#print axioms ASTA_question
#print axioms ASTA_question2
#print axioms ASTA_question3
#print axioms ASTA_questionR
#print axioms ASTB_question
#print axioms ASTB_question_all
#print axioms ASTB_question_r_ENat
#print axioms ASTB_question_r_littleO
#print axioms amir_shapira_tyomkyn_question
#print axioms amir_shapira_tyomkyn_quantitative
#print axioms saveC_pos_of_two_le
#print axioms P1.ASTBridge.isWitnessA_iff
#print axioms P1.ASTBridge.ramseyWitness_iff_isWitnessA
#print axioms P1.ASTBridge.exists_admissibleB_iff
#print axioms P1.ASTBridge.ramseyWitness_iff_exists_admissibleB
#print axioms P1.ASTBridge.isWitnessA_iff_admissibleB
#print axioms P1.ASTBridge.RA_eq_ramseyR
#print axioms P1.ASTBridge.RB_eq_ramseyR
#print axioms P1.ASTBridge.RB_eq_top_iff
#print axioms P1.ASTBridge.ramseyWitness_filter
#print axioms P1.ASTBridge.containsA_iff_containsK
#print axioms P1.ASTBridge.containsKPartiteB_iff
#print axioms P1.ASTBridge.inducedB_iff
