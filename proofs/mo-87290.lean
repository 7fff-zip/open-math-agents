import OMAStatements.S_mo_87290
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_87290.main := by
  refine ⟨MvPolynomial.X 3 * MvPolynomial.X 5 * MvPolynomial.X 0 +
      MvPolynomial.X 3 * MvPolynomial.X 6 * MvPolynomial.X 2 +
      MvPolynomial.X 4 * MvPolynomial.X 1 * MvPolynomial.X 5,
    MvPolynomial.X 4 * MvPolynomial.X 6, ?_⟩
  intro R _ a b₁ b₂ f₁ g₁ f₂ g₂ h₁ h₂
  simp only [map_add, map_mul, MvPolynomial.aeval_X]
  simp only [Matrix.cons_val]
  have h : (f₁ * a + g₁ * b₁) * (f₂ * a + g₂ * b₂) = 1 := by rw [h₁, h₂, one_mul]
  linear_combination h
