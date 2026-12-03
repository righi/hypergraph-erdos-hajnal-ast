import Mathlib

/-!
# Lists and patterns (proof-v3 §1, following Mubayi §3)

Interface shared by the §2 (pattern inequality) and §3 (entropy split / Theorem 1) work.
`V : Fin k → Finset α`, lists `X : Lists V s` (list `i` has `s` entries from `V i`, repeats allowed),
`X` uniform on the Fintype `Lists V s`.
-/

namespace P1

open Finset

variable {α : Type*} [DecidableEq α] {k : ℕ}

/-- `𝒳 = V_1^s × ⋯ × V_k^s`. -/
abbrev Lists (V : Fin k → Finset α) (s : ℕ) : Type _ := (i : Fin k) → Fin s → ↥(V i)

/-- `x_a = (x_{1,a_1}, …, x_{k,a_k})`. -/
def xa {V : Fin k → Finset α} {s : ℕ} (X : Lists V s) (a : Fin k → Fin s) : Fin k → α :=
  fun i => (X i (a i) : α)

/-- `J(X) = {a ∈ [s]^k : x_a ∈ T}`. -/
def patJ {V : Fin k → Finset α} {s : ℕ} (T : Finset (Fin k → α)) (X : Lists V s) :
    Finset (Fin k → Fin s) :=
  univ.filter fun a => xa X a ∈ T

/-- `ρ(J) = |{X : J ⊆ J(X)}| / |𝒳|`. -/
noncomputable def rhoJ (V : Fin k → Finset α) (s : ℕ) (T : Finset (Fin k → α))
    (J : Finset (Fin k → Fin s)) : ℝ :=
  ((univ.filter fun X : Lists V s => J ⊆ patJ T X).card : ℝ) / (Fintype.card (Lists V s) : ℝ)

/-- `ρ_full = ρ([s]^k)`. -/
noncomputable def rhoFull (V : Fin k → Finset α) (s : ℕ) (T : Finset (Fin k → α)) : ℝ :=
  rhoJ V s T univ

/-- **Lemma 2.2** (Mubayi eq. (12)) as an interface statement:
`ρ(J) ≤ ρ_full^{|J|/s^k}` for every `J ⊆ [s]^k`. -/
def Lemma22Stmt : Prop :=
  ∀ {α : Type} [DecidableEq α] (k s N : ℕ) (V : Fin k → Finset α),
    1 ≤ s → 1 ≤ N → (∀ i, (V i).card = N) →
    ∀ (T : Finset (Fin k → α)), T ⊆ Fintype.piFinset V → T.Nonempty →
    ∀ J : Finset (Fin k → Fin s),
      rhoJ V s T J ≤ rhoFull V s T ^ ((J.card : ℝ) / (s : ℝ) ^ k)

end P1
