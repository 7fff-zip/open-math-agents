import Mathlib

namespace OMA.S_arxiv_2510_00020

/-- The multiplicity of the cyclotomic factor for prime exponents at least eleven. -/
def cyclotomicMultiplicity (p : ℕ) : ℕ := if p % 6 = 1 then 2 else 1

/-- Mirimanoff's irreducibility conjecture for the residual Cauchy polynomials. -/
theorem main :
    ∀ p : ℕ, p.Prime → 11 ≤ p →
      ∃ E : Polynomial ℚ, Irreducible E ∧
        (Polynomial.X + 1) ^ p - Polynomial.X ^ p - 1 =
          Polynomial.X * (Polynomial.X + 1) *
            (Polynomial.X ^ 2 + Polynomial.X + 1) ^ cyclotomicMultiplicity p * E := by
  sorry

end OMA.S_arxiv_2510_00020
