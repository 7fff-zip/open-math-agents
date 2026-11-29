import Mathlib

/-!
# A393377: lower bound on Mahler measure for {-1,0,1}-polynomials

Source: https://oeis.org/A393377
Credit: @max-otc

Claim: every non-cyclotomic polynomial of any degree with coefficients in {-1,0,1} has Mahler measure at least 1.17628081825991750654407..., which is the Mahler measure of Lehmer's polynomial.
Conventions: the Mahler measure is |leading coeff| times the product of max(1,|z|) over the complex roots with multiplicity.
Non-cyclotomic is read as Mahler measure > 1 (by Kronecker, measure 1 for a nonzero integer polynomial means a monomial times cyclotomic factors).
Not stated here: the table of the minima M(d) for d = 3..12, and the decimal digits of the constant (it is defined as the Mahler measure of Lehmer's polynomial).
-/

namespace OMA.S_oeis_a393377

open Polynomial

/-- Mahler measure of an integer polynomial. -/
noncomputable def mahler (p : ℤ[X]) : ℝ :=
  |(p.leadingCoeff : ℝ)| *
    (((p.map (Int.castRingHom ℂ)).roots).map (fun z => max 1 ‖z‖)).prod

/-- Lehmer's polynomial X^10+X^9-X^7-X^6-X^5-X^4-X^3+X+1. -/
noncomputable def lehmer : ℤ[X] :=
  X ^ 10 + X ^ 9 - X ^ 7 - X ^ 6 - X ^ 5 - X ^ 4 - X ^ 3 + X + 1

theorem main : ∀ p : ℤ[X], (∀ i, p.coeff i ∈ ({-1, 0, 1} : Set ℤ)) → p ≠ 0 →
    1 < mahler p → mahler lehmer ≤ mahler p := by
  sorry

end OMA.S_oeis_a393377
