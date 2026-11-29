import Mathlib

/-!
# Singular points of real algebraic varieties need not form a small set

Source: https://mathoverflow.net/questions/394503

Question (MathOverflow 394503, 2021). For complex algebraic varieties the singular locus has
measure zero, because proper Zariski closed subsets do. How does one prove that the singular
points of a real algebraic variety have measure zero?

`main` records the counterexample from the comments: this fails over `ℝ`. For the real
hypersurface `x^2 + y^2 = 0` in `ℝ^3` the real points form the line `x = y = 0`, and every
real point is singular (all partial derivatives of the defining polynomial vanish there). So
the singular points make up the whole real locus, a line, and are not a null subset of it.

Conventions:
* Points of `ℝ^3` are functions `Fin 3 → ℝ` with coordinates `x 0, x 1, x 2`.
* A real point `x` of the hypersurface `p = 0` is singular when every partial derivative
  `∂p/∂x_i` vanishes at `x`.
-/

namespace OMA.S_mo_394503

/-- There is a nonzero real polynomial `p` in three variables whose real zero set is the line
`x 0 = x 1 = 0`, all of whose real zeros are singular points. -/
theorem main :
    ∃ p : MvPolynomial (Fin 3) ℝ, p ≠ 0 ∧
      {x : Fin 3 → ℝ | MvPolynomial.eval x p = 0} = {x | x 0 = 0 ∧ x 1 = 0} ∧
      ∀ x : Fin 3 → ℝ, MvPolynomial.eval x p = 0 →
        ∀ i : Fin 3, MvPolynomial.eval x (MvPolynomial.pderiv i p) = 0 := by
  sorry

end OMA.S_mo_394503
