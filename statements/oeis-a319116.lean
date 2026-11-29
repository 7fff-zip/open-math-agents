import Mathlib

/-!
# OEIS A319116: Signs of the Maclaurin coefficients of 1/(exp(x) + π/2)

Source: https://oeis.org/A319116

The Maclaurin series is represented by the formal multiplicative inverse of
the exponential series plus the constant π/2.
-/

namespace OMA.S_oeis_a319116

theorem main :
    ∃ series : PowerSeries ℝ,
      (PowerSeries.exp ℝ + PowerSeries.C (Real.pi / 2)) * series = 1 ∧
      ∀ n : ℕ, Real.sign (PowerSeries.coeff n series) =
        Real.sign (Real.cos (((n + 1 : ℕ) : ℝ) *
          Real.arctan (Real.pi / Real.log (Real.pi / 2)))) := by
  sorry

end OMA.S_oeis_a319116
