import Mathlib

/-! MathOverflow 117146. Group the ordered words by their multiplicities.
A histogram contributes its multinomial weight exactly when its polynomial
is divisible by the cyclotomic polynomial. This uses only exact arithmetic. -/
namespace OMA.S_mo_117146

noncomputable def histogram {n : ℕ} (c : Fin n → ℕ) : Polynomial ℚ :=
  ∑ j, Polynomial.monomial j.val (c j : ℚ)

theorem main : ∀ (n : ℕ), 0 < n → ∀ (ζ : ℂ), IsPrimitiveRoot ζ n →
    (∑ x : Fin n → Fin n, if (∑ i, ζ^(x i).val) = 0 then 1 else 0 : ℕ) =
    ∑ c ∈ Finset.piAntidiag (Finset.univ : Finset (Fin n)) n,
      if (histogram c) %ₘ (Polynomial.cyclotomic n ℚ) = 0 then Nat.multinomial Finset.univ c else 0 := by sorry

end OMA.S_mo_117146
