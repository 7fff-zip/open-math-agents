import Mathlib

/-!
# OEIS A360581: asymptotics conjecture (Kotesovec)

Source: https://oeis.org/A360581

Credit: @max-otc

Claim: A(x) is the power series over ℚ with A(0) = 1 and [x^n] A^n/(1+x*A^n)^n = 0 for all n > 0. Then a(n) = [x^n] A(x) satisfies a(n) ~ c * n! * n^alpha / W^n, where W = LambertW(1) (the real number with W*exp W = 1), alpha = 3W - 2 + 1/(1+W), and c = 0.1881608377753...
Conventions: offset 0. The series is characterized by the stated conditions (they determine it uniquely). The constant c is stated as existing with |c - 0.1881608377753| < 1e-12, since only a truncated decimal is given.
Not stated here: the numeric value alpha = 0.33953... (it follows from the closed form).
-/

namespace OMA.S_oeis_a360581

/-- The conjectured asymptotic for the coefficients of A. -/
theorem main : ∀ A : PowerSeries ℚ, PowerSeries.coeff 0 A = 1 →
    (∀ n : ℕ, 0 < n →
      PowerSeries.coeff n (A ^ n * ((1 + PowerSeries.X * A ^ n) ^ n)⁻¹) = 0) →
    ∀ w : ℝ, w * Real.exp w = 1 →
      ∃ c : ℝ, |c - 0.1881608377753| < 1e-12 ∧
        Asymptotics.IsEquivalent Filter.atTop
          (fun n : ℕ => ((PowerSeries.coeff n A : ℚ) : ℝ))
          (fun n : ℕ => c * (n.factorial : ℝ) * (n : ℝ) ^ (3 * w - 2 + 1 / (1 + w)) / w ^ n) := by
  sorry

end OMA.S_oeis_a360581
