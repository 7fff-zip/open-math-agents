import Mathlib

/-!
# A Nullstellensatz over the ring of square-zero variables

Source: https://mathoverflow.net/questions/432151

The coefficient ring consists of real polynomials in countably many variables
modulo the squares of the individual variables. The proposed conclusion is
ordinary ideal membership for a polynomial vanishing on every common zero,
when each generator has zero constant term.
-/

namespace OMA.S_mo_432151

noncomputable def squaredVariables : Ideal (MvPolynomial ℕ ℝ) :=
  Ideal.span (Set.range (fun i : ℕ => (MvPolynomial.X i : MvPolynomial ℕ ℝ) ^ 2))

abbrev Coefficients := (MvPolynomial ℕ ℝ) ⧸ squaredVariables

theorem main :
    ∀ (n k : ℕ) (p : Fin k → MvPolynomial (Fin n) Coefficients)
      (f : MvPolynomial (Fin n) Coefficients),
      (∀ i, MvPolynomial.constantCoeff (p i) = 0) →
      (∀ x : Fin n → Coefficients, (∀ i, MvPolynomial.eval x (p i) = 0) →
        MvPolynomial.eval x f = 0) →
      f ∈ Ideal.span (Set.range p) := by
  sorry

end OMA.S_mo_432151
