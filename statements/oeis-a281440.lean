import Mathlib

/-!
# OEIS A281440: E.g.f. C(x) with C(x) = cosh( Integral C(x)^7 dx )

Source: https://oeis.org/A281440
Credit: Sudharsan Rajendiran

A281440(n) is the coefficient of `x^(2n)/(2n)!` in the e.g.f. `C(x)` satisfying
`C(x) = cosh( Integral C(x)^7 dx )` (offset 0). Peter Bala conjectured (Feb 19 2026) that for every
positive integer `k` the sequence `a(n)` reduced modulo `k` is eventually periodic with period dividing
`phi(k)^2`.

Conventions: with `S(x) = sinh( Integral C(x)^7 dx )`, the pair `(C, S)` is the unique pair of formal
power series over `ℚ` with `C(0) = 1`, `S(0) = 0`, `C' = C^7 S` and `S' = C^8` (the coefficients are
determined recursively). We take such `C, S` as hypotheses and set `a(n) = (2n)! [x^(2n)] C`.
Eventual periodicity with period dividing `phi(k)^2` is stated as: there is `N` such that for all
`n ≥ N`, `a(n + phi(k)^2) - a(n)` is `k` times an integer (the terms are integers).
-/

namespace OMA.S_oeis_a281440

/-- `a(n) = (2n)! [x^(2n)] C` for a power series `C`. -/
noncomputable def a (C : PowerSeries ℚ) (n : ℕ) : ℚ :=
  ((2 * n).factorial : ℚ) * PowerSeries.coeff (2 * n) C

theorem main :
    ∀ C S : PowerSeries ℚ, PowerSeries.constantCoeff C = 1 → PowerSeries.constantCoeff S = 0 →
      PowerSeries.derivative ℚ C = C ^ 7 * S → PowerSeries.derivative ℚ S = C ^ 8 →
      ∀ k : ℕ, 0 < k → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        ∃ z : ℤ, a C (n + Nat.totient k ^ 2) - a C n = (k : ℚ) * z := by
  sorry

end OMA.S_oeis_a281440
