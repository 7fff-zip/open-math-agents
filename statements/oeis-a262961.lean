import Mathlib

/-!
# OEIS A262961: Crandall numbers

Source: https://oeis.org/A262961
Credit: Sudharsan Rajendiran

A262961(n) = (2/Pi)^4 Integral_{t>=0} ([Pi I_0(t)]^2 - [K_0(t)]^2) I_0(t) [K_0(t)]^5 (2t)^(2n-1) dt
for n ≥ 1 (a(0) is not defined: the integral diverges). Anton Mellit and David Broadhurst define the
sequence to be the round of the integral, with the conjecture that this rounding is exact, i.e. that
each of these integrals is an integer. We state: for every n ≥ 1 the value is an integer.

Conventions: the modified Bessel functions are given by their standard representations,
I_0(t) = Σ_{k ≥ 0} (t/2)^(2k) / (k!)^2 and, for t > 0, K_0(t) = ∫_0^∞ exp(-t cosh u) du.
The outer integral is the Lebesgue integral over t ∈ (0, ∞); for n ≥ 1 the integrand is integrable.
-/

namespace OMA.S_oeis_a262961

/-- The modified Bessel function of the first kind `I_0(t) = Σ_k (t/2)^(2k) / (k!)^2`. -/
noncomputable def besselI0 (t : ℝ) : ℝ := ∑' k : ℕ, (t / 2) ^ (2 * k) / ((k.factorial : ℝ) ^ 2)

/-- The modified Bessel function of the second kind `K_0(t) = ∫_0^∞ exp(-t cosh u) du` (t > 0). -/
noncomputable def besselK0 (t : ℝ) : ℝ := ∫ u in Set.Ioi (0 : ℝ), Real.exp (-t * Real.cosh u)

/-- The Crandall number integral `(2/π)^4 ∫_0^∞ ((π I_0)^2 - K_0^2) I_0 K_0^5 (2t)^(2n-1) dt`. -/
noncomputable def crandall (n : ℕ) : ℝ :=
  (2 / Real.pi) ^ 4 * ∫ t in Set.Ioi (0 : ℝ),
    ((Real.pi * besselI0 t) ^ 2 - besselK0 t ^ 2) * besselI0 t * besselK0 t ^ 5 *
      (2 * t) ^ (2 * n - 1)

theorem main : ∀ n : ℕ, 1 ≤ n → ∃ m : ℤ, crandall n = m := by
  sorry

end OMA.S_oeis_a262961
