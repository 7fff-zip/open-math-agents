import Mathlib

/-!
# A194554: The absolute imaginary part of i to the power exp(π)

Source: https://oeis.org/A194554
Credit: @Aryan-Poonacha
-/

namespace OMA.S_oeis_a194554

/-- Schanuel's conjecture. The algebraic rank of the arguments together with
their exponentials is the maximum size of an algebraically independent subset. -/
def Schanuel : Prop := ∀ (n : ℕ) (z : Fin n → ℂ), LinearIndependent ℚ z →
  (n : ℕ∞) ≤ (AlgebraicIndependent.matroid ℚ ℂ).eRk
    (Set.range z ∪ Set.range (Complex.exp ∘ z))

/-- The OEIS comment concerns the whole complex number, using the principal power. -/
theorem main : Schanuel →
    Transcendental ℚ (Complex.I ^ (Real.exp Real.pi : ℂ)) := by
  sorry

end OMA.S_oeis_a194554
