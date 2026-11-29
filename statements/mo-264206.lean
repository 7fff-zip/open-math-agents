import Mathlib

/-!
Source: https://mathoverflow.net/questions/264206

The asker's clarification focuses on full rank and finite condition numbers.
We characterize all attainable triples of finite condition numbers for
rectangular matrix products.
-/

open Matrix

namespace OMA.S_mo_264206

/-- Squared Euclidean norm. -/
def normSq {n : ℕ} (x : Fin n → ℝ) : ℝ := ∑ i, (x i) ^ 2

/-- The exact extremal stretch factors, attained on unit vectors. -/
def HasStretch {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (lo hi : ℝ) : Prop :=
  (∀ x, lo ^ 2 * normSq x ≤ normSq (A *ᵥ x) ∧
    normSq (A *ᵥ x) ≤ hi ^ 2 * normSq x) ∧
  (∃ x, normSq x = 1 ∧ normSq (A *ᵥ x) = lo ^ 2) ∧
  (∃ x, normSq x = 1 ∧ normSq (A *ᵥ x) = hi ^ 2)

/-- Finite spectral condition number. For a wide matrix the extremal stretches
are taken on its transpose, which has the same list of singular values. -/
def HasCondition {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (κ : ℝ) : Prop :=
  ∃ lo hi : ℝ, 0 < lo ∧ 0 ≤ hi ∧ κ = hi / lo ∧
    (if m < n then HasStretch Aᵀ lo hi else HasStretch A lo hi)

theorem main :
    ∀ a b c : ℝ,
      (∃ m n p : ℕ, ∃ (A : Matrix (Fin m) (Fin n) ℝ) (B : Matrix (Fin n) (Fin p) ℝ),
        HasCondition A a ∧ HasCondition B b ∧ HasCondition (A * B) c) ↔
      1 ≤ a ∧ 1 ≤ b ∧ 1 ≤ c := by sorry

end OMA.S_mo_264206
