import Mathlib

/-!
# OEIS A192628: nonvanishing exponents of the reciprocal of the mod-2 sigma generating function

Source: https://oeis.org/A192628
Credit: Sudharsan Rajendiran

Let `Sigma(q) = Sum_{k>=0} sigma(k) q^k` with `sigma(0) := 1`, with coefficients reduced modulo 2.
A192628 (offset 0) lists the exponents `k` of the nonvanishing monomials of `1/Sigma(q)` over GF(2):
`0, 1, 3, 7, 9, 11, 19, ...`. The entry gives the density upper bound `1/16` and the conjectured
density `1/32` of this set.

Conventions: `Sigma` is the power series over `ZMod 2` with coefficients `1` at `0` and `sigma k`
(cast to `ZMod 2`) at `k >= 1`; its inverse is the power-series inverse (constant coefficient `1`).
The natural density statement is
`#{k < N : k ∈ S} / N → 1/32` as `N → ∞`.
-/

namespace OMA.S_oeis_a192628

/-- The binary generating function of `sigma`, with `sigma(0) := 1`. -/
noncomputable def Sigma : PowerSeries (ZMod 2) :=
  PowerSeries.mk fun k => if k = 0 then 1 else ((ArithmeticFunction.sigma 1 k : ℕ) : ZMod 2)

/-- The set of terms of A192628: exponents with nonzero coefficient in `1/Sigma`. -/
def S : Set ℕ := {k | PowerSeries.coeff k Sigma⁻¹ ≠ 0}

/-- The number of terms below `N`. -/
noncomputable def count (N : ℕ) : ℕ := by
  classical
  exact ((Finset.range N).filter (fun k => k ∈ S)).card

theorem main :
    Filter.Tendsto (fun N : ℕ => (count N : ℝ) / N) Filter.atTop (nhds (1 / 32)) := by
  sorry

end OMA.S_oeis_a192628
