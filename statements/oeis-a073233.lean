import Mathlib

/-!
# A073233: Decimal expansion of Pi^Pi.

Source: https://oeis.org/A073233
Credit: @Aryan-Poonacha

The weak form in the entry is the Schanuel Subset Conjecture of Marques
and Sondow (arXiv:1212.6931). Its field containment uses the field of
algebraic numbers as the base.
-/

namespace OMA.S_oeis_a073233

def schanuelSubsetConjecture : Prop :=
  ∀ (n : ℕ) (z b : Fin n → ℂ), LinearIndependent ℚ z → Function.Injective b →
    Set.range b ⊆ Set.range z ∪ Set.range (Complex.exp ∘ z) →
    Set.range z ∪ Set.range (Complex.exp ∘ z) ⊆
      IntermediateField.adjoin (algebraicClosure ℚ ℂ) (Set.range b) →
    AlgebraicIndependent ℚ b

theorem main : schanuelSubsetConjecture → Transcendental ℚ (Real.pi ^ Real.pi) := by
  sorry

end OMA.S_oeis_a073233
