import P1Lean.Defs
import P1Lean.Entropy
import P1Lean.Pattern.Defs

/-!
# Proposition 2.3, Lemma 3.1, Theorem 1, Corollaries 2 and 3 of proof-v3.md

Lemma 2.2 (`Lemma22Stmt`) is taken as a hypothesis.
-/

open Finset Real P1Entropy

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace P1

section Counting

variable {α : Type*} [DecidableEq α] {k : ℕ}

lemma card_lists {V : Fin k → Finset α} {s N : ℕ} (hN : ∀ i, (V i).card = N) :
    Fintype.card (Lists V s) = (N ^ s) ^ k := by
  simp [Lists, Fintype.card_pi, hN]

/-- Number of lists with prescribed `x_a`. -/
lemma card_xa_eq {V : Fin k → Finset α} {s N : ℕ} (hN : ∀ i, (V i).card = N)
    (a : Fin k → Fin s) (w : Fin k → α) (hw : w ∈ Fintype.piFinset V) :
    #{X : Lists V s | xa X a = w} = (N ^ (s - 1)) ^ k := by
  have hw' : ∀ i, w i ∈ V i := Fintype.mem_piFinset.mp hw
  have h : (univ.filter fun X : Lists V s => xa X a = w) =
      Fintype.piFinset
        (fun i => univ.filter fun f : Fin s → ↥(V i) => f (a i) = ⟨w i, hw' i⟩) := by
    ext X
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset, xa, funext_iff,
      Subtype.ext_iff]
  rw [h, Fintype.card_piFinset]
  have h1 : ∀ i, #(univ.filter fun f : Fin s → ↥(V i) => f (a i) = ⟨w i, hw' i⟩)
      = N ^ (s - 1) := by
    intro i
    have := Fintype.card_filter_piFinset_const_eq_of_mem (univ : Finset ↥(V i)) (a i)
      (mem_univ ⟨w i, hw' i⟩)
    rw [Fintype.piFinset_univ] at this
    rw [this, card_univ, Fintype.card_coe, hN, Fintype.card_fin]
  simp [h1]

/-- Equidistribution of `x_a`: `#{X : x_a ∈ T} · N^k = |T| · |𝒳|`. -/
lemma card_xa_mem {V : Fin k → Finset α} {s N : ℕ} (hN : ∀ i, (V i).card = N) (hs : 1 ≤ s)
    (a : Fin k → Fin s) (T : Finset (Fin k → α)) (hT : T ⊆ Fintype.piFinset V) :
    #{X : Lists V s | xa X a ∈ T} * N ^ k = #T * Fintype.card (Lists V s) := by
  rw [card_eq_sum_card_fiberwise (f := fun X : Lists V s => xa X a) (t := T)
    (by intro X hX; simpa using hX)]
  have : ∀ w ∈ T, #{X ∈ (univ.filter fun X : Lists V s => xa X a ∈ T) | xa X a = w}
      = (N ^ (s - 1)) ^ k := by
    intro w hw
    rw [filter_filter, ← card_xa_eq hN a w (hT hw)]
    congr 1
    apply filter_congr
    intro X _
    constructor
    · exact fun h => h.2
    · intro h; exact ⟨h ▸ hw, h⟩
  rw [sum_congr rfl this, sum_const, smul_eq_mul, card_lists hN, mul_assoc, ← mul_pow,
    ← pow_succ, Nat.sub_add_cancel hs]

lemma card_lists_pos {V : Fin k → Finset α} {s N : ℕ} (hN : ∀ i, (V i).card = N) (hN1 : 1 ≤ N) :
    0 < Fintype.card (Lists V s) := by
  rw [card_lists hN]; positivity

/-- Real form: `Pr[x_a ∈ T] = |T| / N^k`. -/
lemma prob_xa_mem {V : Fin k → Finset α} {s N : ℕ} (hN : ∀ i, (V i).card = N) (hs : 1 ≤ s)
    (hN1 : 1 ≤ N) (a : Fin k → Fin s) (T : Finset (Fin k → α)) (hT : T ⊆ Fintype.piFinset V) :
    (#{X : Lists V s | xa X a ∈ T} : ℝ) / Fintype.card (Lists V s) = (#T : ℝ) / (N : ℝ) ^ k := by
  have h := card_xa_mem hN hs a T hT
  have hc : (0 : ℝ) < Fintype.card (Lists V s) := by exact_mod_cast card_lists_pos hN hN1
  have hNk : (0 : ℝ) < (N : ℝ) ^ k := by positivity
  rw [div_eq_div_iff hc.ne' hNk.ne']
  exact_mod_cast h

end Counting

/-! ### Transport to a `Type`-valued ambient set (Lemma 2.2 is stated for `α : Type`) -/

section Transport

variable {β : Type*} [DecidableEq β] {k N : ℕ}

/-- The model classes `V'_i = {i} × Fin N` in `Fin k × Fin N`. -/
def transV (k N : ℕ) (i : Fin k) : Finset (Fin k × Fin N) :=
  univ.map ⟨fun j => (i, j), fun a b h => by simpa using h⟩

lemma mem_transV {i : Fin k} {p : Fin k × Fin N} : p ∈ transV k N i ↔ p.1 = i := by
  constructor
  · intro h
    obtain ⟨j, -, rfl⟩ := mem_map.mp h
    rfl
  · intro h
    obtain ⟨a, b⟩ := p
    subst h
    exact mem_map.mpr ⟨b, mem_univ _, rfl⟩

lemma card_transV (i : Fin k) : (transV k N i).card = N := by
  simp [transV]

/-- The chosen bijections `V_i ≃ Fin N`. -/
noncomputable def transE (V : Fin k → Finset β) (hN : ∀ i, (V i).card = N) (i : Fin k) :
    ↥(V i) ≃ Fin N :=
  (V i).equivFinOfCardEq (hN i)

/-- The induced bijection of list spaces. -/
noncomputable def transPhi (V : Fin k → Finset β) (hN : ∀ i, (V i).card = N) (s : ℕ) :
    Lists V s ≃ Lists (transV k N) s where
  toFun X i j := ⟨(i, transE V hN i (X i j)), mem_transV.mpr rfl⟩
  invFun Y i j := (transE V hN i).symm (Y i j).1.2
  left_inv X := by funext i j; simp
  right_inv Y := by
    funext i j
    apply Subtype.ext
    have h1 := mem_transV.mp (Y i j).2
    ext
    · simp [h1]
    · simp

/-- The transported target set. -/
noncomputable def transT (V : Fin k → Finset β) (hN : ∀ i, (V i).card = N)
    (T : Finset (Fin k → β)) : Finset (Fin k → Fin k × Fin N) :=
  (Fintype.piFinset (transV k N)).filter
    fun w => (fun i => (((transE V hN i).symm (w i).2 : ↥(V i)) : β)) ∈ T

lemma patJ_transPhi (V : Fin k → Finset β) (hN : ∀ i, (V i).card = N) (s : ℕ)
    (T : Finset (Fin k → β)) (X : Lists V s) :
    patJ (transT V hN T) (transPhi V hN s X) = patJ T X := by
  ext a
  simp only [patJ, mem_filter, mem_univ, true_and, transT, Fintype.mem_piFinset, xa, transPhi,
    Equiv.coe_fn_mk, Equiv.symm_apply_apply]
  constructor
  · exact fun h => h.2
  · exact fun h => ⟨fun i => mem_transV.mpr rfl, h⟩

lemma rhoJ_trans (V : Fin k → Finset β) (hN : ∀ i, (V i).card = N) (s : ℕ)
    (T : Finset (Fin k → β)) (J : Finset (Fin k → Fin s)) :
    rhoJ (transV k N) s (transT V hN T) J = rhoJ V s T J := by
  unfold rhoJ
  rw [Fintype.card_congr (transPhi V hN s)]
  congr 2
  symm
  apply card_equiv (transPhi V hN s)
  intro X
  simp only [mem_filter, mem_univ, true_and, patJ_transPhi]

/-- Lemma 2.2 in any universe, from the `Type`-level statement. -/
theorem lemma22_any (h22 : Lemma22Stmt) {V : Fin k → Finset β} {s : ℕ} (hs : 1 ≤ s)
    (hN1 : 1 ≤ N) (hN : ∀ i, (V i).card = N) {T : Finset (Fin k → β)}
    (hT : T ⊆ Fintype.piFinset V) (hTne : T.Nonempty) (J : Finset (Fin k → Fin s)) :
    rhoJ V s T J ≤ rhoFull V s T ^ ((J.card : ℝ) / (s : ℝ) ^ k) := by
  have hsub : transT V hN T ⊆ Fintype.piFinset (transV k N) := filter_subset _ _
  have hne : (transT V hN T).Nonempty := by
    obtain ⟨v, hv⟩ := hTne
    have hv' : ∀ i, v i ∈ V i := Fintype.mem_piFinset.mp (hT hv)
    refine ⟨fun i => (i, transE V hN i ⟨v i, hv' i⟩), ?_⟩
    simp only [transT, mem_filter, Fintype.mem_piFinset, Equiv.symm_apply_apply]
    exact ⟨fun i => mem_transV.mpr rfl, hv⟩
  have := h22 k s N (transV k N) hs hN1 (fun i => card_transV i) (transT V hN T) hsub hne J
  unfold rhoFull at this ⊢
  rwa [rhoJ_trans, rhoJ_trans] at this

end Transport

/-! ### Proposition 2.3 -/

section Prop23

variable {α : Type*} [DecidableEq α] {k : ℕ}

/-- Fact 1.2 (counting form): `∑_X |J(X)| · N^k = s^k |T| |𝒳|`. -/
lemma sum_card_patJ {V : Fin k → Finset α} {s N : ℕ} (hN : ∀ i, (V i).card = N) (hs : 1 ≤ s)
    (T : Finset (Fin k → α)) (hT : T ⊆ Fintype.piFinset V) :
    (∑ X : Lists V s, #(patJ T X)) * N ^ k = s ^ k * #T * Fintype.card (Lists V s) := by
  have h1 : ∀ X : Lists V s,
      #(patJ T X) = ∑ a : Fin k → Fin s, if xa X a ∈ T then 1 else 0 := by
    intro X; rw [patJ, card_filter]
  simp_rw [h1]
  rw [sum_comm]
  simp_rw [← card_filter]
  rw [sum_mul]
  simp_rw [card_xa_mem hN hs _ T hT]
  rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, smul_eq_mul,
    mul_assoc]

/-- Fact 1.1: `ρ_full > 0`. -/
lemma rhoFull_pos {V : Fin k → Finset α} {s N : ℕ} (hN : ∀ i, (V i).card = N) (hN1 : 1 ≤ N)
    {T : Finset (Fin k → α)} (hT : T ⊆ Fintype.piFinset V) (hTne : T.Nonempty) :
    0 < rhoFull V s T := by
  obtain ⟨v, hv⟩ := hTne
  have hv' : ∀ i, v i ∈ V i := Fintype.mem_piFinset.mp (hT hv)
  let X0 : Lists V s := fun i _ => ⟨v i, hv' i⟩
  have hxa : ∀ a, xa X0 a = v := fun a => rfl
  have hX0 : patJ T X0 = univ := by
    ext a; simp [patJ, hxa, hv]
  unfold rhoFull rhoJ
  apply div_pos
  · exact_mod_cast card_pos.mpr ⟨X0, by simp [hX0]⟩
  · exact_mod_cast card_lists_pos hN hN1

lemma prob_patJ_le_rhoJ {V : Fin k → Finset α} {s : ℕ} (T : Finset (Fin k → α))
    (X : Lists V s) :
    prob (fun Y : Lists V s => patJ T Y) (patJ T X) ≤ rhoJ V s T (patJ T X) := by
  rw [prob_def]; unfold rhoJ
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast card_le_card (fun Y hY => by
    simp only [mem_filter, mem_univ, true_and] at hY ⊢
    rw [hY])

/-- **Proposition 2.3**, from Lemma 2.2 for the given `V, s, T`. -/
theorem prop23_of_local {V : Fin k → Finset α} {s N : ℕ} (hs : 1 ≤ s) (hN1 : 1 ≤ N)
    (hN : ∀ i, (V i).card = N) {T : Finset (Fin k → α)} (hT : T ⊆ Fintype.piFinset V)
    (hTne : T.Nonempty)
    (L22 : ∀ J : Finset (Fin k → Fin s),
      rhoJ V s T J ≤ rhoFull V s T ^ ((J.card : ℝ) / (s : ℝ) ^ k)) :
    (2 : ℝ) ^ (-entropy (fun X : Lists V s => patJ T X) / ((#T : ℝ) / (N : ℝ) ^ k))
      ≤ rhoFull V s T := by
  set ρ := rhoFull V s T with hρ
  have hρpos : 0 < ρ := rhoFull_pos hN hN1 hT hTne
  have hc : (0 : ℝ) < Fintype.card (Lists V s) := by exact_mod_cast card_lists_pos hN hN1
  have hsk : (0 : ℝ) < (s : ℝ) ^ k := by
    have : (0 : ℝ) < s := by exact_mod_cast hs
    positivity
  have hNk : (0 : ℝ) < (N : ℝ) ^ k := by
    have : (0 : ℝ) < N := by exact_mod_cast hN1
    positivity
  have hp : (0 : ℝ) < (#T : ℝ) / (N : ℝ) ^ k := by
    have : (0 : ℝ) < #T := by exact_mod_cast hTne.card_pos
    positivity
  have hpt : ∀ X : Lists V s, logb 2 (prob (fun Y : Lists V s => patJ T Y) (patJ T X))
      ≤ ((#(patJ T X) : ℝ) / (s : ℝ) ^ k) * logb 2 ρ := by
    intro X
    have h1 := prob_patJ_le_rhoJ T X
    have h0 := prob_pos (fun Y : Lists V s => patJ T Y) X
    calc logb 2 (prob _ (patJ T X)) ≤ logb 2 (ρ ^ ((#(patJ T X) : ℝ) / (s : ℝ) ^ k)) :=
          logb_le_logb_of_le one_lt_two h0 (h1.trans (L22 _))
      _ = _ := logb_rpow_eq_mul_logb_of_pos hρpos
  have hsum := sum_le_sum (fun X (_ : X ∈ (univ : Finset (Lists V s))) => hpt X)
  rw [← sum_mul, ← sum_div] at hsum
  have hfact : (∑ X : Lists V s, (#(patJ T X) : ℝ))
      = (s : ℝ) ^ k * #T * Fintype.card (Lists V s) / (N : ℝ) ^ k := by
    have := sum_card_patJ hN hs T hT
    rw [eq_div_iff hNk.ne']
    exact_mod_cast this
  rw [hfact] at hsum
  have key : -entropy (fun X : Lists V s => patJ T X) ≤ (#T : ℝ) / (N : ℝ) ^ k * logb 2 ρ := by
    rw [entropy_eq_expect, sum_neg_distrib, neg_div, neg_neg, div_le_iff₀ hc]
    refine hsum.trans (le_of_eq ?_)
    field_simp
  calc (2 : ℝ) ^ (-entropy (fun X : Lists V s => patJ T X) / ((#T : ℝ) / (N : ℝ) ^ k))
      ≤ 2 ^ (logb 2 ρ) := by
        apply rpow_le_rpow_of_exponent_le one_le_two
        rw [div_le_iff₀ hp]
        linarith [key]
    _ = ρ := rpow_logb two_pos (by norm_num) hρpos

/-- **Proposition 2.3** (assuming Lemma 2.2): `ρ_full ≥ 2^{−H(J(X))/p}`, `p = |T|/N^k`. -/
theorem prop23 (h22 : Lemma22Stmt) {V : Fin k → Finset α} {s N : ℕ} (hs : 1 ≤ s) (hN1 : 1 ≤ N)
    (hN : ∀ i, (V i).card = N) {T : Finset (Fin k → α)} (hT : T ⊆ Fintype.piFinset V)
    (hTne : T.Nonempty) :
    (2 : ℝ) ^ (-entropy (fun X : Lists V s => patJ T X) / ((#T : ℝ) / (N : ℝ) ^ k))
      ≤ rhoFull V s T :=
  prop23_of_local hs hN1 hN hT hTne (lemma22_any h22 hs hN1 hN hT hTne)

end Prop23

/-! ### Lemma 3.1 (entropy split) -/

section Lemma31

variable {α : Type*} [DecidableEq α] {k : ℕ}

/-- `S = (1[x_a ∈ Σ])_a`. -/
def Svec (V : Fin k → Finset α) (P : Finset (Finset α)) {s : ℕ} (X : Lists V s) :
    (Fin k → Fin s) → Bool := fun a => decide (xa X a ∈ simplices V P)

/-- `D = (1[x_a ∈ Σ ∖ G])_a`. -/
def Dvec (V : Fin k → Finset α) (P : Finset (Finset α)) (G : Finset (Fin k → α)) {s : ℕ}
    (X : Lists V s) : (Fin k → Fin s) → Bool := fun a => decide (xa X a ∈ simplices V P \ G)

/-- Index set for the `B` variables: `(i, b)` with `b ∈ [s]^{[k]∖{i}}`. -/
abbrev BIdx (k s : ℕ) := (i : Fin k) × ({j : Fin k // j ≠ i} → Fin s)

lemma card_BIdx (k s : ℕ) : Fintype.card (BIdx k s) = k * s ^ (k - 1) := by
  simp [BIdx, Fintype.card_sigma]

/-- `B_{i,b} = 1[{x_{ℓ,b_ℓ} : ℓ ≠ i} ∈ P]`. -/
def Bvec (V : Fin k → Finset α) (P : Finset (Finset α)) {s : ℕ} (X : Lists V s) :
    BIdx k s → Bool := fun p =>
  decide (((univ.erase p.1).attach.image
    fun l => (X l.1 (p.2 ⟨l.1, ne_of_mem_erase l.2⟩) : α)) ∈ P)

lemma image_erase_xa {V : Fin k → Finset α} {s : ℕ} (X : Lists V s) (a : Fin k → Fin s)
    (i : Fin k) :
    (univ.erase i).image (xa X a) = (univ.erase i).attach.image
      (fun l => (X l.1 ((fun j : {j // j ≠ i} => a j.1) ⟨l.1, ne_of_mem_erase l.2⟩) : α)) := by
  ext x
  simp only [mem_image, mem_attach, true_and, Subtype.exists, xa]
  constructor
  · rintro ⟨l, hl, rfl⟩; exact ⟨l, hl, rfl⟩
  · rintro ⟨l, hl, rfl⟩; exact ⟨l, hl, rfl⟩

lemma xa_mem_piFinset {V : Fin k → Finset α} {s : ℕ} (X : Lists V s) (a : Fin k → Fin s) :
    xa X a ∈ Fintype.piFinset V :=
  Fintype.mem_piFinset.mpr fun i => (X i (a i)).2

lemma Svec_eq (V : Fin k → Finset α) (P : Finset (Finset α)) {s : ℕ} (X : Lists V s) :
    Svec V P X = fun a => decide (∀ i, Bvec V P X ⟨i, fun j => a j.1⟩ = true) := by
  funext a
  simp only [Svec, Bvec, simplices, mem_filter, decide_eq_true_eq, xa_mem_piFinset, true_and]
  congr 1
  apply propext
  apply forall_congr'
  intro i
  rw [image_erase_xa]

/-- `H(S) ≤ H(B) ≤ k s^{k−1}`. -/
lemma entropy_Svec_le (V : Fin k → Finset α) (P : Finset (Finset α)) (s : ℕ) :
    entropy (fun X : Lists V s => Svec V P X) ≤ (k : ℝ) * (s : ℝ) ^ (k - 1) := by
  have : (fun X : Lists V s => Svec V P X) =
      (fun B : BIdx k s → Bool => fun a : Fin k → Fin s =>
        decide (∀ i, B ⟨i, fun j => a j.1⟩ = true)) ∘ (fun X => Bvec V P X) := by
    funext X; exact Svec_eq V P X
  rw [this]
  refine (entropy_comp_le _ _).trans ?_
  refine (entropy_le_card_of_bool_vec _).trans ?_
  rw [card_BIdx]; push_cast; rfl

/-- `H(D_a | S_a) = σ′ h(η′)`. -/
lemma condEntropy_Da_Sa {V : Fin k → Finset α} {P : Finset (Finset α)} {G : Finset (Fin k → α)}
    {s N : ℕ} (hN : ∀ i, (V i).card = N) (hs : 1 ≤ s) (hN1 : 1 ≤ N)
    (hGS : G ⊆ simplices V P) (hGne : G.Nonempty) (a : Fin k → Fin s) :
    condEntropy (fun X : Lists V s => Dvec V P G X a) (fun X => Svec V P X a)
      = sigmaDens V P N * hb (etaDefect V P G) := by
  rw [condEntropy_bool_univ, Fintype.sum_bool]
  have hSsub : simplices V P ⊆ Fintype.piFinset V := filter_subset _ _
  have hDsub : simplices V P \ G ⊆ Fintype.piFinset V := sdiff_subset.trans hSsub
  have hc : (0 : ℝ) < Fintype.card (Lists V s) := by exact_mod_cast card_lists_pos hN hN1
  have hNk : (0 : ℝ) < (N : ℝ) ^ k := by
    have : (0 : ℝ) < N := by exact_mod_cast hN1
    positivity
  have hSpos : (0 : ℝ) < #(simplices V P) := by
    exact_mod_cast (hGne.mono hGS).card_pos
  -- the `false` fibre contributes 0
  have hfalse : condProb (fun X : Lists V s => Dvec V P G X a) true
      (fun X => Svec V P X a) false = 0 := by
    unfold condProb probOn
    rw [filter_filter]
    have : (univ.filter fun X : Lists V s => Svec V P X a = false ∧ Dvec V P G X a = true) = ∅ := by
      apply filter_false_of_mem
      intro X _ h
      simp only [Svec, Dvec, decide_eq_false_iff_not, decide_eq_true_eq, mem_sdiff] at h
      exact h.1 h.2.1
    rw [this]; simp
  have hS : (univ.filter fun X : Lists V s => Svec V P X a = true)
      = univ.filter fun X : Lists V s => xa X a ∈ simplices V P := by
    simp [Svec]
  have hSD : (univ.filter fun X : Lists V s => Svec V P X a = true ∧ Dvec V P G X a = true)
      = univ.filter fun X : Lists V s => xa X a ∈ simplices V P \ G := by
    apply filter_congr
    intro X _
    simp only [Svec, Dvec, decide_eq_true_eq, mem_sdiff]
    tauto
  have hprob : prob (fun X : Lists V s => Svec V P X a) true = sigmaDens V P N := by
    rw [prob_def, hS, prob_xa_mem hN hs hN1 a _ hSsub, sigmaDens]
  have hcond : condProb (fun X : Lists V s => Dvec V P G X a) true
      (fun X => Svec V P X a) true = etaDefect V P G := by
    unfold condProb probOn
    rw [filter_filter, hSD, hS]
    have h1 := prob_xa_mem hN hs hN1 a _ hSsub (V := V) (s := s)
    have h2 := prob_xa_mem hN hs hN1 a _ hDsub (V := V) (s := s)
    have hnum : (#(univ.filter fun X : Lists V s => xa X a ∈ simplices V P \ G) : ℝ)
        = #(simplices V P \ G) * Fintype.card (Lists V s) / (N : ℝ) ^ k := by
      rw [div_eq_div_iff hc.ne' hNk.ne'] at h2; field_simp; linarith
    have hden : (#(univ.filter fun X : Lists V s => xa X a ∈ simplices V P) : ℝ)
        = #(simplices V P) * Fintype.card (Lists V s) / (N : ℝ) ^ k := by
      rw [div_eq_div_iff hc.ne' hNk.ne'] at h1; field_simp; linarith
    rw [hnum, hden, etaDefect, card_sdiff_of_subset hGS,
      Nat.cast_sub (card_le_card hGS)]
    field_simp
  rw [hfalse, hprob, hcond]
  simp only [binEnt2_zero, mul_zero, add_zero]
  rfl

/-- **Lemma 3.1** (entropy split): for `∅ ≠ G ⊆ Σ` and `s ≥ 1`,
`H(J(X)) ≤ k s^{k−1} + σ′ s^k h(η′)`. -/
theorem lemma31 {V : Fin k → Finset α} {P : Finset (Finset α)} {G : Finset (Fin k → α)}
    {s N : ℕ} (hN : ∀ i, (V i).card = N) (hs : 1 ≤ s) (hN1 : 1 ≤ N)
    (hGS : G ⊆ simplices V P) (hGne : G.Nonempty) :
    entropy (fun X : Lists V s => patJ G X)
      ≤ (k : ℝ) * (s : ℝ) ^ (k - 1) + sigmaDens V P N * (s : ℝ) ^ k * hb (etaDefect V P G) := by
  have hdet : Determines univ (fun X : Lists V s => (Dvec V P G X, Svec V P X))
      (fun X => patJ G X) := by
    intro X _ Y _ h
    have hD := congrArg Prod.fst h
    have hS := congrArg Prod.snd h
    simp only at hD hS
    ext a
    have h1 := congrFun hD a
    have h2 := congrFun hS a
    simp only [Dvec, Svec, decide_eq_decide, mem_sdiff] at h1 h2
    simp only [patJ, mem_filter, mem_univ, true_and]
    have hG : ∀ v, v ∈ G ↔ v ∈ simplices V P ∧ ¬ (v ∈ simplices V P ∧ v ∉ G) := by
      intro v
      constructor
      · intro hv; exact ⟨hGS hv, fun h => h.2 hv⟩
      · rintro ⟨h1, h2⟩; by_contra h; exact h2 ⟨h1, h⟩
    rw [hG (xa X a), hG (xa Y a), h1, h2]
  calc entropy (fun X : Lists V s => patJ G X)
      ≤ entropy (fun X : Lists V s => (Dvec V P G X, Svec V P X)) :=
        entropy_le_of_determines hdet
    _ = entropy (fun X : Lists V s => Svec V P X)
          + condEntropy (fun X : Lists V s => Dvec V P G X) (fun X => Svec V P X) :=
        entropy_pair _ _
    _ ≤ (k : ℝ) * (s : ℝ) ^ (k - 1)
          + ∑ a, condEntropy (fun X : Lists V s => Dvec V P G X a) (fun X => Svec V P X) :=
        add_le_add (entropy_Svec_le V P s)
          (condEntropy_pi_le_sum (fun a (X : Lists V s) => Dvec V P G X a) _)
    _ ≤ (k : ℝ) * (s : ℝ) ^ (k - 1)
          + ∑ a, condEntropy (fun X : Lists V s => Dvec V P G X a) (fun X => Svec V P X a) := by
        refine add_le_add le_rfl ?_
        apply sum_le_sum
        intro a _
        exact condEntropy_le_comp (fun X : Lists V s => Dvec V P G X a) (fun X => Svec V P X)
          (fun f => f a)
    _ = _ := by
        simp_rw [condEntropy_Da_Sa hN hs hN1 hGS hGne]
        rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
          nsmul_eq_mul]
        push_cast
        ring

end Lemma31

/-! ### Theorem 1: the extraction step -/

section Extraction

variable {α : Type*} [DecidableEq α] {k : ℕ}

/-- Events depending on list `i` only: `#{X : Q(X_i)} · N^s = #{f : Q f} · |𝒳|`. -/
lemma card_filter_coord {V : Fin k → Finset α} {s N : ℕ} (hN : ∀ i, (V i).card = N) (i : Fin k)
    (Q : (Fin s → ↥(V i)) → Prop) [DecidablePred Q] :
    #{X : Lists V s | Q (X i)} * N ^ s = #{f : Fin s → ↥(V i) | Q f} * Fintype.card (Lists V s) := by
  set c := ∏ j ∈ univ.erase i, #(univ : Finset (Fin s → ↥(V j))) with hc
  have hfib : ∀ f : Fin s → ↥(V i), #{X : Lists V s | X i = f} = c := by
    intro f
    have := Fintype.card_filter_piFinset_eq_of_mem
      (fun j => (univ : Finset (Fin s → ↥(V j)))) i (mem_univ f)
    rw [Fintype.piFinset_univ] at this
    exact this
  have h1 : #{X : Lists V s | Q (X i)} = #{f : Fin s → ↥(V i) | Q f} * c := by
    rw [card_eq_sum_card_fiberwise (f := fun X : Lists V s => X i)
      (t := univ.filter Q) (by intro X hX; simpa using hX)]
    rw [← smul_eq_mul, ← sum_const]
    apply sum_congr rfl
    intro f hf
    rw [filter_filter, ← hfib f]
    congr 1
    apply filter_congr
    intro X _
    simp only [mem_filter, mem_univ, true_and] at hf
    constructor
    · exact fun h => h.2
    · intro h; exact ⟨h ▸ hf, h⟩
  have h2 : Fintype.card (Lists V s) = N ^ s * c := by
    rw [Fintype.card_pi, ← mul_prod_erase univ _ (mem_univ i)]
    simp [hc, hN]
  rw [h1, h2]; ring

/-- Functions `Fin s → γ` with at most `m` distinct values: at most `C(N,m) m^s`. -/
lemma card_small_image {γ : Type*} [Fintype γ] [DecidableEq γ] {s m : ℕ}
    (hm : m ≤ Fintype.card γ) :
    #{f : Fin s → γ | #(univ.image f) ≤ m} ≤ (Fintype.card γ).choose m * m ^ s := by
  have hsub : (univ.filter fun f : Fin s → γ => #(univ.image f) ≤ m) ⊆
      (univ.powersetCard m).biUnion (fun A : Finset γ => Fintype.piFinset fun _ => A) := by
    intro f hf
    simp only [mem_filter, mem_univ, true_and] at hf
    obtain ⟨A, hfA, -, hA⟩ := exists_subsuperset_card_eq (subset_univ (univ.image f)) hf
      (by rwa [card_univ])
    simp only [mem_biUnion, mem_powersetCard, Fintype.mem_piFinset]
    exact ⟨A, ⟨subset_univ _, hA⟩, fun j => hfA (mem_image_of_mem f (mem_univ j))⟩
  refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
  rw [sum_congr rfl (g := fun _ => m ^ s)]
  · rw [sum_const, card_powersetCard, card_univ, smul_eq_mul]
  · intro A hA
    rw [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin,
      (mem_powersetCard.mp hA).2]

/-- If `G ⊉ K(t,…,t)`, every full `X` has a list with at most `t−1` distinct entries. -/
lemma full_has_small_list {V : Fin k → Finset α} {s t : ℕ} (G : Finset (Fin k → α))
    (hK : ¬ PartiteContainsK V G t) (X : Lists V s) (hX : univ ⊆ patJ G X) :
    ∃ i, #(univ.image (X i)) < t := by
  by_contra hcon
  simp only [not_exists, not_lt] at hcon
  apply hK
  choose U' hU' hc using fun i => exists_subset_card_eq (hcon i)
  refine ⟨fun i => (U' i).map (Function.Embedding.subtype _), fun i => ⟨?_, ?_⟩, ?_⟩
  · intro x hx
    obtain ⟨y, -, rfl⟩ := mem_map.mp hx
    exact y.2
  · rw [card_map, hc]
  · intro u hu
    rw [Fintype.mem_piFinset] at hu
    have : ∀ i, ∃ j, (X i j : α) = u i := by
      intro i
      obtain ⟨y, hy, hyu⟩ := mem_map.mp (hu i)
      obtain ⟨j, -, hj⟩ := mem_image.mp (hU' i hy)
      exact ⟨j, by rw [hj]; exact hyu⟩
    choose a ha using this
    have hxa : xa X a = u := funext ha
    have := hX (mem_univ a)
    simp only [patJ, mem_filter, mem_univ, true_and] at this
    rwa [hxa] at this

/-- Union bound: if `G ⊉ K(t,…,t)` then `ρ_full ≤ k C(N,t−1) ((t−1)/N)^s`. -/
lemma rhoFull_le_of_not_contains {V : Fin k → Finset α} {s N t : ℕ}
    (hN : ∀ i, (V i).card = N) (hN1 : 1 ≤ N) (ht1 : 1 ≤ t) (htN : t ≤ N + 1)
    (G : Finset (Fin k → α)) (hK : ¬ PartiteContainsK V G t) :
    rhoFull V s G ≤ (k : ℝ) * ((N.choose (t - 1) : ℝ) * ((t - 1 : ℕ) : ℝ) ^ s) / (N : ℝ) ^ s := by
  have hc : (0 : ℝ) < Fintype.card (Lists V s) := by exact_mod_cast card_lists_pos hN hN1
  have hNs : (0 : ℝ) < (N : ℝ) ^ s := by
    have : (0 : ℝ) < N := by exact_mod_cast hN1
    positivity
  have hsub : (univ.filter fun X : Lists V s => univ ⊆ patJ G X) ⊆
      univ.biUnion (fun i => univ.filter fun X : Lists V s => #(univ.image (X i)) ≤ t - 1) := by
    intro X hX
    simp only [mem_filter, mem_univ, true_and] at hX
    obtain ⟨i, hi⟩ := full_has_small_list G hK X hX
    simp only [mem_biUnion, mem_univ, mem_filter, true_and]
    exact ⟨i, by omega⟩
  have hcount : ∀ i : Fin k,
      (#{X : Lists V s | #(univ.image (X i)) ≤ t - 1} : ℝ) * (N : ℝ) ^ s
        ≤ (N.choose (t - 1) : ℝ) * ((t - 1 : ℕ) : ℝ) ^ s * Fintype.card (Lists V s) := by
    intro i
    have h1 := card_filter_coord hN i (s := s) (fun f => #(univ.image f) ≤ t - 1)
    have h2 := card_small_image (γ := ↥(V i)) (s := s) (m := t - 1)
      (by rw [Fintype.card_coe, hN]; omega)
    rw [Fintype.card_coe, hN] at h2
    have h3 : (#{X : Lists V s | #(univ.image (X i)) ≤ t - 1} : ℝ) * (N : ℝ) ^ s
        = (#{f : Fin s → ↥(V i) | #(univ.image f) ≤ t - 1} : ℝ) * Fintype.card (Lists V s) := by
      exact_mod_cast h1
    rw [h3]
    gcongr
    exact_mod_cast h2
  unfold rhoFull rhoJ
  rw [div_le_div_iff₀ hc hNs]
  calc (#{X : Lists V s | univ ⊆ patJ G X} : ℝ) * (N : ℝ) ^ s
      ≤ (∑ i : Fin k, (#{X : Lists V s | #(univ.image (X i)) ≤ t - 1} : ℝ)) * (N : ℝ) ^ s := by
        gcongr
        exact_mod_cast (card_le_card hsub).trans card_biUnion_le
    _ = ∑ i : Fin k, (#{X : Lists V s | #(univ.image (X i)) ≤ t - 1} : ℝ) * (N : ℝ) ^ s := by
        rw [sum_mul]
    _ ≤ ∑ _i : Fin k, (N.choose (t - 1) : ℝ) * ((t - 1 : ℕ) : ℝ) ^ s
          * Fintype.card (Lists V s) := sum_le_sum fun i _ => hcount i
    _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- The numerical step: `C(N,t−1) ((t−1)/N)^{2t} < (et/N)^t` for `2 ≤ t ≤ N`. -/
lemma extract_arith (t N : ℕ) (ht : 2 ≤ t) (htN : t ≤ N) :
    (N.choose (t - 1) : ℝ) * ((t - 1 : ℕ) : ℝ) ^ (2 * t) / (N : ℝ) ^ (2 * t)
      < (exp 1 * t / N) ^ t := by
  obtain ⟨m, rfl⟩ : ∃ m, t = m + 1 := ⟨t - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have hm : 1 ≤ m := by omega
  have hN : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hmN : ((m : ℝ) + 1) ≤ N := by exact_mod_cast htN
  have hfac : (0 : ℝ) < (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
  have hC : (N.choose m : ℝ) ≤ (N : ℝ) ^ m / (m.factorial : ℝ) := Nat.choose_le_pow_div m N
  have hE : (m : ℝ) ^ m / (m.factorial : ℝ) ≤ exp m := Real.pow_div_factorial_le_exp (m : ℝ) (by positivity) m
  have step1 : (N.choose m : ℝ) * (m : ℝ) ^ (2 * (m + 1)) / (N : ℝ) ^ (2 * (m + 1))
      ≤ exp m * (m : ℝ) ^ (m + 2) / (N : ℝ) ^ (m + 2) := by
    calc _ ≤ ((N : ℝ) ^ m / (m.factorial : ℝ)) * (m : ℝ) ^ (2 * (m + 1)) / (N : ℝ) ^ (2 * (m + 1)) := by
          gcongr
      _ = ((m : ℝ) ^ m / (m.factorial : ℝ)) * (m : ℝ) ^ (m + 2) / (N : ℝ) ^ (m + 2) := by
          field_simp; ring
      _ ≤ exp m * (m : ℝ) ^ (m + 2) / (N : ℝ) ^ (m + 2) := by gcongr
  refine lt_of_le_of_lt step1 ?_
  have hexp : exp 1 ^ (m + 1) = exp ((m : ℝ) + 1) := by
    rw [← Real.exp_natCast_mul]; push_cast; ring_nf
  rw [div_pow, mul_pow, hexp]
  push_cast
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have hA : (m : ℝ) ^ (m + 2) * (N : ℝ) ^ (m + 1) ≤ ((m : ℝ) + 1) ^ (m + 1) * (N : ℝ) ^ (m + 2) := by
    calc (m : ℝ) ^ (m + 2) * (N : ℝ) ^ (m + 1) ≤ ((m : ℝ) + 1) ^ (m + 2) * (N : ℝ) ^ (m + 1) := by
          gcongr; linarith
      _ = ((m : ℝ) + 1) ^ (m + 1) * ((m : ℝ) + 1) * (N : ℝ) ^ (m + 1) := by ring
      _ ≤ ((m : ℝ) + 1) ^ (m + 1) * (N : ℝ) * (N : ℝ) ^ (m + 1) := by gcongr
      _ = _ := by ring
  have hB : 0 < ((m : ℝ) + 1) ^ (m + 1) * (N : ℝ) ^ (m + 2) := by positivity
  have hlt : exp (m : ℝ) < exp ((m : ℝ) + 1) := exp_lt_exp.mpr (by linarith)
  calc exp (m : ℝ) * (m : ℝ) ^ (m + 2) * (N : ℝ) ^ (m + 1)
      = exp (m : ℝ) * ((m : ℝ) ^ (m + 2) * (N : ℝ) ^ (m + 1)) := by ring
    _ ≤ exp (m : ℝ) * (((m : ℝ) + 1) ^ (m + 1) * (N : ℝ) ^ (m + 2)) := by gcongr
    _ < exp ((m : ℝ) + 1) * (((m : ℝ) + 1) ^ (m + 1) * (N : ℝ) ^ (m + 2)) := by gcongr
    _ = _ := by ring

end Extraction

/-! ### Theorem 1 -/

section Theorem1

/-- `2^{−(t log(N/(et)) − log k)} = k (et/N)^t`. -/
lemma two_rpow_neg_rhs (k t N : ℕ) (hk : 1 ≤ k) (ht : 1 ≤ t) (hN : 1 ≤ N) :
    (2 : ℝ) ^ (-((t : ℝ) * logb 2 ((N : ℝ) / (exp 1 * t)) - logb 2 k))
      = k * (exp 1 * t / N) ^ t := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have htR : (0 : ℝ) < t := by exact_mod_cast (by omega : 0 < t)
  have hNR : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hx : 0 < (N : ℝ) / (exp 1 * t) := by positivity
  rw [neg_sub, rpow_sub two_pos, rpow_logb two_pos (by norm_num) hkR, mul_comm (t : ℝ),
    rpow_mul (by norm_num), rpow_logb two_pos (by norm_num) hx, rpow_natCast,
    div_eq_mul_inv, ← inv_pow, inv_div]

/-- **Theorem 1 (Entropy-Defect Blow-up Lemma)**, assuming Lemma 2.2. -/
theorem theorem1_of (h22 : Lemma22Stmt) {α : Type*} [DecidableEq α] (k N t : ℕ) (hk : 2 ≤ k)
    (V : Fin k → Finset α) (hV : PairwiseDisjointClasses V) (hN : ∀ i, (V i).card = N)
    (P : Finset (Finset α)) (hP : IsPartiteGraph k V P)
    (hσ : 0 < sigmaDens V P N)
    (G : Finset (Fin k → α)) (hGS : G ⊆ simplices V P) (hGne : G.Nonempty)
    (ht2 : 2 ≤ t) (htN : t ≤ N)
    (hyp : ((k : ℝ) * (2 * t : ℝ) ^ (k - 1) / sigmaDens V P N
              + (2 * t : ℝ) ^ k * hb (etaDefect V P G)) / (1 - etaDefect V P G)
            ≤ (t : ℝ) * Real.logb 2 ((N : ℝ) / (Real.exp 1 * t)) - Real.logb 2 k) :
    PartiteContainsK V G t := by
  by_contra hK
  have hN1 : 1 ≤ N := by omega
  have hs : 1 ≤ 2 * t := by omega
  have hGsubV : G ⊆ Fintype.piFinset V := hGS.trans (filter_subset _ _)
  have hSpos : (0 : ℝ) < #(simplices V P) := by exact_mod_cast (hGne.mono hGS).card_pos
  have hGpos : (0 : ℝ) < #G := by exact_mod_cast hGne.card_pos
  have hNk : (0 : ℝ) < (N : ℝ) ^ k := by
    have : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    positivity
  have h1η : 1 - etaDefect V P G = #G / #(simplices V P) := by rw [etaDefect]; ring
  have h1ηpos : 0 < 1 - etaDefect V P G := by rw [h1η]; positivity
  have hp : (#G : ℝ) / (N : ℝ) ^ k = sigmaDens V P N * (1 - etaDefect V P G) := by
    rw [h1η, sigmaDens]; field_simp
  have hH := lemma31 (s := 2 * t) hN hs hN1 hGS hGne
  have hA := (div_le_iff₀ h1ηpos).mp hyp
  have hHR : entropy (fun X : Lists V (2 * t) => patJ G X)
      ≤ ((t : ℝ) * Real.logb 2 ((N : ℝ) / (Real.exp 1 * t)) - Real.logb 2 k)
        * (sigmaDens V P N * (1 - etaDefect V P G)) := by
    have : entropy (fun X : Lists V (2 * t) => patJ G X) ≤ sigmaDens V P N *
        ((k : ℝ) * (2 * t : ℝ) ^ (k - 1) / sigmaDens V P N
              + (2 * t : ℝ) ^ k * hb (etaDefect V P G)) := by
      refine hH.trans (le_of_eq ?_)
      push_cast
      field_simp
    refine this.trans ?_
    calc _ ≤ sigmaDens V P N * (((t : ℝ) * Real.logb 2 ((N : ℝ) / (Real.exp 1 * t))
          - Real.logb 2 k) * (1 - etaDefect V P G)) := mul_le_mul_of_nonneg_left hA hσ.le
      _ = _ := by ring
  have hlow := prop23 h22 (s := 2 * t) hs hN1 hN hGsubV hGne
  rw [hp] at hlow
  have hexp : -((t : ℝ) * Real.logb 2 ((N : ℝ) / (Real.exp 1 * t)) - Real.logb 2 k)
      ≤ -entropy (fun X : Lists V (2 * t) => patJ G X)
        / (sigmaDens V P N * (1 - etaDefect V P G)) := by
    rw [le_div_iff₀ (mul_pos hσ h1ηpos)]; linarith
  have hlow2 : (k : ℝ) * (exp 1 * t / N) ^ t ≤ rhoFull V (2 * t) G := by
    rw [← two_rpow_neg_rhs k t N (by omega) (by omega) hN1]
    exact (rpow_le_rpow_of_exponent_le one_le_two hexp).trans hlow
  have hup := rhoFull_le_of_not_contains (s := 2 * t) hN hN1 (by omega) (by omega) G hK
  have harith := extract_arith t N ht2 htN
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have : (k : ℝ) * ((N.choose (t - 1) : ℝ) * ((t - 1 : ℕ) : ℝ) ^ (2 * t)) / (N : ℝ) ^ (2 * t)
      < k * (exp 1 * t / N) ^ t := by
    rw [mul_div_assoc]; exact mul_lt_mul_of_pos_left harith hkpos
  linarith

end Theorem1

/-! ### (1.1), Corollary 2 and Corollary 3 -/

section Corollaries

/-- Inequality (1.1) (the specification `P1.Spec.hb_le` of `Statements.lean`). -/
theorem hb_le' (η : ℝ) (h0 : 0 < η) (h1 : η ≤ 1) :
    hb η ≤ η * Real.logb 2 (Real.exp 1 / η) :=
  binEnt2_le_mul_logb h0 h1

lemma hb_monotoneOn : MonotoneOn hb (Set.Icc 0 (1 / 2)) := binEnt2_monotoneOn

/-- **Corollary 2**, assuming Lemma 2.2. -/
theorem corollary2_of (h22 : Lemma22Stmt) {α : Type*} [DecidableEq α] (k N t : ℕ) (hk : 2 ≤ k)
    (V : Fin k → Finset α) (hV : PairwiseDisjointClasses V) (hN : ∀ i, (V i).card = N)
    (P : Finset (Finset α)) (hP : IsPartiteGraph k V P)
    (G : Finset (Fin k → α)) (hGS : G ⊆ simplices V P)
    (σ η : ℝ) (hσ0 : 0 < σ) (hσ : σ ≤ sigmaDens V P N)
    (hη : etaDefect V P G ≤ η) (hη2 : η ≤ 1 / 2)
    (hNk : k ^ 2 ≤ N) (ht2 : 2 ≤ t) (htN : (t : ℝ) ≤ Real.sqrt N / Real.exp 1)
    (hyp : (k : ℝ) * (2 * t : ℝ) ^ (k - 1) / σ + (2 * t : ℝ) ^ k * hb η
            ≤ (1 / 8) * t * Real.logb 2 N) :
    PartiteContainsK V G t := by
  have hN4 : 4 ≤ N := le_trans (by nlinarith) hNk
  have hNR : (4 : ℝ) ≤ N := by exact_mod_cast hN4
  have hNpos : (0 : ℝ) < N := by linarith
  have htR : (2 : ℝ) ≤ t := by exact_mod_cast ht2
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hσ' : 0 < sigmaDens V P N := lt_of_lt_of_le hσ0 hσ
  have hNk' : (0 : ℝ) < (N : ℝ) ^ k := by positivity
  have hSpos : (0 : ℝ) < #(simplices V P) := by
    have := hσ'; rw [sigmaDens] at this
    exact (div_pos_iff_of_pos_right hNk').mp this
  have hGle : (#G : ℝ) ≤ #(simplices V P) := by exact_mod_cast card_le_card hGS
  have hη'0 : 0 ≤ etaDefect V P G := by
    rw [etaDefect, sub_nonneg, div_le_one hSpos]; exact hGle
  have hGhalf : (1 : ℝ) / 2 ≤ #G / #(simplices V P) := by
    have := hη.trans hη2; rw [etaDefect] at this; linarith
  have hGne : G.Nonempty := by
    rw [← card_pos]
    by_contra h0
    simp only [not_lt, nonpos_iff_eq_zero] at h0
    rw [h0] at hGhalf; simp at hGhalf; linarith
  -- t ≤ N
  have he1 : (1 : ℝ) ≤ exp 1 := by
    have := add_one_le_exp (1 : ℝ); linarith
  have hsq : Real.sqrt N ^ 2 = N := Real.sq_sqrt hNpos.le
  have hsqpos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hNpos
  have het : exp 1 * t ≤ Real.sqrt N := by
    have := (le_div_iff₀ (exp_pos 1)).mp htN; linarith
  have htN' : t ≤ N := by
    have h1 : (t : ℝ) ≤ Real.sqrt N := le_trans (by nlinarith) het
    have h2 : Real.sqrt N ≤ N := by nlinarith
    exact_mod_cast h1.trans h2
  apply theorem1_of h22 k N t hk V hV hN P hP hσ' G hGS hGne ht2 htN'
  set L := Real.logb 2 N with hLdef
  have hL : 0 ≤ L := Real.logb_nonneg one_lt_two (by linarith)
  -- right-hand side ≥ (t/4) L
  have hlogsq : Real.logb 2 (Real.sqrt N) = L / 2 := by
    have := Real.logb_pow 2 (Real.sqrt N) 2
    rw [hsq] at this; push_cast at this; linarith
  have hR1 : L / 2 ≤ Real.logb 2 ((N : ℝ) / (exp 1 * t)) := by
    rw [← hlogsq]
    apply Real.logb_le_logb_of_le one_lt_two hsqpos
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have hR2 : Real.logb 2 k ≤ L / 2 := by
    have h := Real.logb_pow 2 (k : ℝ) 2
    have h2 : Real.logb 2 ((k : ℝ) ^ 2) ≤ L :=
      Real.logb_le_logb_of_le one_lt_two (by positivity) (by exact_mod_cast hNk)
    push_cast at h; linarith
  have hRHS : (t : ℝ) / 4 * L ≤ (t : ℝ) * Real.logb 2 ((N : ℝ) / (exp 1 * t)) - Real.logb 2 k := by
    nlinarith
  -- left-hand side ≤ (t/4) L
  have hhb : hb (etaDefect V P G) ≤ hb η :=
    hb_monotoneOn ⟨hη'0, hη.trans hη2⟩ ⟨hη'0.trans hη, hη2⟩ hη
  have h1 : (k : ℝ) * (2 * t : ℝ) ^ (k - 1) / sigmaDens V P N
      ≤ (k : ℝ) * (2 * t : ℝ) ^ (k - 1) / σ :=
    div_le_div_of_nonneg_left (by positivity) hσ0 hσ
  have h2 : (2 * t : ℝ) ^ k * hb (etaDefect V P G) ≤ (2 * t : ℝ) ^ k * hb η :=
    mul_le_mul_of_nonneg_left hhb (by positivity)
  have hX0 : 0 ≤ (k : ℝ) * (2 * t : ℝ) ^ (k - 1) / sigmaDens V P N
      + (2 * t : ℝ) ^ k * hb (etaDefect V P G) := by
    have : 0 ≤ hb (etaDefect V P G) := binEnt2_nonneg hη'0 (by linarith)
    positivity
  have h1η : (1 : ℝ) / 2 ≤ 1 - etaDefect V P G := by linarith
  calc _ ≤ 2 * ((k : ℝ) * (2 * t : ℝ) ^ (k - 1) / sigmaDens V P N
        + (2 * t : ℝ) ^ k * hb (etaDefect V P G)) := by
        rw [div_le_iff₀ (by linarith)]; nlinarith
    _ ≤ 2 * ((1 / 8) * t * L) := by linarith
    _ = (t : ℝ) / 4 * L := by ring
    _ ≤ _ := hRHS

/-- **Corollary 3**, assuming Lemma 2.2. -/
theorem corollary3_of (h22 : Lemma22Stmt) {α : Type*} [DecidableEq α] (k N t : ℕ) (hk : 2 ≤ k)
    (V : Fin k → Finset α) (hV : PairwiseDisjointClasses V) (hN : ∀ i, (V i).card = N)
    (P : Finset (Finset α)) (hP : IsPartiteGraph k V P)
    (G : Finset (Fin k → α)) (hGS : G ⊆ simplices V P)
    (σ η : ℝ) (hσ0 : 0 < σ) (hσ : σ ≤ sigmaDens V P N)
    (hη : etaDefect V P G ≤ η) (hη2 : η ≤ 1 / 2)
    (hNk : k ^ 2 ≤ N) (ht2 : 2 ≤ t) (htN : (t : ℝ) ≤ Real.sqrt N / Real.exp 1)
    (hdef : (2 : ℝ) ^ (k + 4) * hb η * (t : ℝ) ^ (k - 1) ≤ Real.logb 2 N)
    (hsimp : (k : ℝ) * 2 ^ (k + 3) * (t : ℝ) ^ (k - 2) ≤ σ * Real.logb 2 N) :
    PartiteContainsK V G t := by
  apply corollary2_of h22 k N t hk V hV hN P hP G hGS σ η hσ0 hσ hη hη2 hNk ht2 htN
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  have e1 : m + 2 - 1 = m + 1 := by omega
  have e2 : m + 2 - 2 = m := by omega
  rw [e1] at hdef ⊢
  rw [e2] at hsimp
  have htR : (0 : ℝ) ≤ t := by positivity
  set L := Real.logb 2 N
  have hA : (2 * t : ℝ) ^ (m + 2) * hb η ≤ t * L / 16 := by
    have : (2 * t : ℝ) ^ (m + 2) * hb η = (t / 16) * ((2 : ℝ) ^ (m + 2 + 4) * hb η * t ^ (m + 1)) := by
      ring
    rw [this]
    have := mul_le_mul_of_nonneg_left hdef (by positivity : (0 : ℝ) ≤ t / 16)
    linarith
  have hB : ((m + 2 : ℕ) : ℝ) * (2 * t : ℝ) ^ (m + 1) / σ ≤ t * L / 16 := by
    rw [div_le_iff₀ hσ0]
    have : ((m + 2 : ℕ) : ℝ) * (2 * t : ℝ) ^ (m + 1)
        = (t / 16) * (((m + 2 : ℕ) : ℝ) * 2 ^ (m + 2 + 3) * t ^ m) := by
      push_cast; ring
    rw [this]
    have := mul_le_mul_of_nonneg_left hsimp (by positivity : (0 : ℝ) ≤ t / 16)
    linarith
  linarith

end Corollaries

end P1
