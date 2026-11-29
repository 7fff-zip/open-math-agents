import Mathlib

/-!
# Smaller positive root of f₁f₂ - f₃f₄ with coefficients in {-1,0,1}

Source: https://mathoverflow.net/questions/268014

Credit: @max-otc

Claim: there is K > 0 such that for all f₁,…,f₄ ∈ ℤ[X] with all coefficients in {-1,0,1},
if g = f₁f₂ - f₃f₄ is nonzero, then every positive real root x of g satisfies x ≥ K.
Conventions: roots are real, positive means x > 0, and the polynomials are over ℤ.
Not stated here: the remark about bounding |a_{k+1}|/|a_k| for the first nonzero coefficient a_k.
-/

namespace OMA.S_mo_268014

/-- All coefficients of the integer polynomial lie in {-1,0,1}. -/
def SmallCoeffs (f : Polynomial ℤ) : Prop :=
  ∀ i, f.coeff i = -1 ∨ f.coeff i = 0 ∨ f.coeff i = 1

theorem main : ∃ K : ℝ, 0 < K ∧
    ∀ f₁ f₂ f₃ f₄ : Polynomial ℤ,
      SmallCoeffs f₁ → SmallCoeffs f₂ → SmallCoeffs f₃ → SmallCoeffs f₄ →
      f₁ * f₂ - f₃ * f₄ ≠ 0 →
      ∀ x : ℝ, 0 < x → Polynomial.aeval x (f₁ * f₂ - f₃ * f₄) = 0 → K ≤ x := by
  sorry

end OMA.S_mo_268014
