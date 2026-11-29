import Mathlib

/-!
# MathOverflow 168784: short integral bases of the lattice `ℤ^J ∩ p^⊥`

Source: https://mathoverflow.net/questions/168784
Credit: Sudharsan Rajendiran

Let `p` be a primitive point of `ℤ^J` and `Λ' = ℤ^J ∩ p^⊥`, a lattice of rank `J - 1`. The question
asks whether `Λ'` always has an integral basis `ω_1, ..., ω_{J-1}` with `|ω_j| ≤ |p|` for every `j`
(true for `J = 2`). We state the affirmative answer for every `J`.

Conventions: points are `Fin J → ℤ`; `p` is primitive when every common divisor of its coordinates
is a unit; `Λ'` is the set of integer vectors `v` with `∑ i, v i * p i = 0`; an integral basis of
`Λ'` is a family `ω : Fin (J - 1) → Λ'` such that every `v ∈ Λ'` is a unique integer combination
`∑ j, c j • ω j`; `|·|` is the Euclidean norm, compared through squared norms.
-/

namespace OMA.S_mo_168784

/-- The squared Euclidean norm of an integer vector. -/
def normSq {J : ℕ} (v : Fin J → ℤ) : ℤ := ∑ i, v i ^ 2

/-- `v` lies in `p^⊥`. -/
def Orth {J : ℕ} (p v : Fin J → ℤ) : Prop := ∑ i, v i * p i = 0

/-- `p` is primitive: every common divisor of its coordinates is a unit. -/
def Primitive {J : ℕ} (p : Fin J → ℤ) : Prop := ∀ d : ℤ, (∀ i, d ∣ p i) → IsUnit d

theorem main :
    ∀ (J : ℕ) (p : Fin J → ℤ), Primitive p →
      ∃ ω : Fin (J - 1) → (Fin J → ℤ), (∀ j, Orth p (ω j)) ∧
        (∀ v : Fin J → ℤ, Orth p v → ∃! c : Fin (J - 1) → ℤ, v = ∑ j, c j • ω j) ∧
        ∀ j, normSq (ω j) ≤ normSq p := by
  sorry

end OMA.S_mo_168784
