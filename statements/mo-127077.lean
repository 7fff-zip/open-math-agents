import Mathlib

/-! Source: https://mathoverflow.net/questions/127077 -/

namespace OMA.S_mo_127077

def mean {n : ℕ} (p : Fin n → ℝ) (v : Fin n → ℕ) : ℝ := ∑ i, p i * v i

def var {n : ℕ} (p u : Fin n → ℝ) : ℝ := (∑ i, p i * (u i)^2) - (∑ i, p i * u i)^2

noncomputable def transformed {n : ℕ} (p : Fin n → ℝ) (v : Fin n → ℕ) (c : ℝ) (i : Fin n) : ℝ :=
  v i / ((v i : ℝ) + c * mean p v)

/-- The parameter ranges over the real numbers for which the displayed
transformation is defined at every support point. -/
def admissible {n : ℕ} (p : Fin n → ℝ) (v : Fin n → ℕ) (c : ℝ) : Prop :=
  ∀ i, (v i : ℝ) + c * mean p v ≠ 0

theorem main : ∀ (n : ℕ) (p : Fin n → ℝ) (v : Fin n → ℕ),
    (∀ i, 0 < p i) → (∑ i, p i) = 1 →
    ((∃ i j, v i ≠ v j) → ∀ B : ℝ, ∃ c, admissible p v c ∧ B < var p (transformed p v c)) ∧
    ((∀ i j, v i = v j) → ∀ c, admissible p v c → var p (transformed p v c) = 0) := by sorry

end OMA.S_mo_127077
