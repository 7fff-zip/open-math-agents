import Mathlib

/-!
# Nonvanishing criterion for a polynomial of polynomials
Source: https://mathoverflow.net/questions/371013

The question permits a choice of finite field. We use the two-element
field and the reading of algebraic tests as polynomial zero or nonzero
tests on the tuple of substituted polynomials.
-/

namespace OMA.S_mo_371013

abbrev R := Polynomial (ZMod 2)

theorem main : ¬ ∀ (n : ℕ) (P : Polynomial (MvPolynomial (Fin n) (ZMod 2))),
    ∃ tests : List (MvPolynomial (Fin n) R),
      ∀ Q Q' : Fin n → R,
        (∀ r ∈ tests, MvPolynomial.eval Q r = 0 ↔ MvPolynomial.eval Q' r = 0) →
        ((∀ Y : R, P.eval₂ (MvPolynomial.aeval Q).toRingHom Y ≠ 0) ↔
          (∀ Y : R, P.eval₂ (MvPolynomial.aeval Q').toRingHom Y ≠ 0)) := by sorry

end OMA.S_mo_371013
