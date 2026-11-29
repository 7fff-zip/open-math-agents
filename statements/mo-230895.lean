import Mathlib

namespace OMA.S_mo_230895

/-- A `3 × 3` real matrix is strictly totally positive if all of its minors are strictly positive. -/
def IsStrictlyTotallyPositive (A : Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  ∀ (k : ℕ) (r c : Fin k → Fin 3), StrictMono r → StrictMono c →
    0 < (A.submatrix r c).det

/-- The set `S` of `3 × 3` strictly totally positive matrices with all proper principal minors `> 1`
and determinant `1`. -/
def InSetS (A : Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  IsStrictlyTotallyPositive A ∧
  (∀ (k : ℕ) (r : Fin k → Fin 3), 1 ≤ k → k < 3 → StrictMono r →
    1 < (A.submatrix r r).det) ∧
  A.det = 1

/--
MathOverflow 230895: Given positive real numbers `λ₁ > λ₂ > λ₃ > 0` with `λ₁ λ₂ λ₃ = 1`,
does there always exist a `3 × 3` strictly totally positive matrix `A` with all proper principal
minors `> 1` and `det A = 1` whose eigenvalues are `λ₁, λ₂, λ₃`?
-/
theorem main :
    ∀ (l₁ l₂ l₃ : ℝ), 0 < l₃ → l₃ < l₂ → l₂ < l₁ → l₁ * l₂ * l₃ = 1 →
      ∃ A : Matrix (Fin 3) (Fin 3) ℝ,
        InSetS A ∧
        A.charpoly =
          (Polynomial.X - Polynomial.C l₁) *
          (Polynomial.X - Polynomial.C l₂) *
          (Polynomial.X - Polynomial.C l₃) := by
  sorry

end OMA.S_mo_230895
