import Mathlib

/-!
# A finite test for characteristic polynomials of symmetric integer matrices

Source: https://mathoverflow.net/questions/86662
Credit: @marcusbuffett

The author asks how to recognize the polynomials, including when all roots are real. For a monic candidate of degree n, the right side searches a finite box of integer entries. The Cauchy bound is calculated from the coefficients of the input polynomial.
-/

namespace OMA.S_mo_86662

theorem main :
    ∀ (n : ℕ) (p : Polynomial ℤ),
      (∃ A : Matrix (Fin n) (Fin n) ℤ, A.IsSymm ∧ A.charpoly = p) ↔
      ∃ A : Matrix (Fin n) (Fin n) ℤ, A.IsSymm ∧ A.charpoly = p ∧
        ∀ i j, |(A i j : ℝ)| ≤ n * ((p.map (Int.castRingHom ℝ)).cauchyBound : ℝ) := by sorry

end OMA.S_mo_86662
