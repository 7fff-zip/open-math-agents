import Mathlib

/-!
# Dickman's constant C_4 equals pi^4/1440 (OEIS A258945)

Source: https://oeis.org/A258945
Credit: @max-otc

Claim: C_4, defined by the integral formula in the OEIS entry, equals pi^4/1440, and the double sum (1/10) * Sum_{i,j>=1} (-1)^(i+j)/(i*j)^2 also equals pi^4/1440. The theorem states both as a conjunction.
Conventions: polylog s z is the power series Sum_{k>=1} z^k/k^s (integer s), as a real tsum. The integral is over (0, 1/2]. zeta(3) is polylog 3 1. At x = 1/2, polylog 1 (-2x) sits at the conditionally convergent point z = -1, where the tsum is 0; this is a single point and does not change the integral.
Not stated here: the decimal expansion digits themselves.
-/

namespace OMA.S_oeis_a258945

/-- Polylogarithm Li_s(z) = Sum_{k>=1} z^k / k^s as a real power series. -/
noncomputable def polylog (s : ℕ) (z : ℝ) : ℝ :=
  ∑' k : ℕ, z ^ (k + 1) / (((k : ℝ) + 1) ^ s)

/-- The integrand in the OEIS formula for C_4. -/
noncomputable def integrand (x : ℝ) : ℝ :=
  (Real.log (x / (2 * x + 1)) * polylog 2 x
    + (1 / 2) * Real.log x ^ 2 * polylog 1 (-2 * x)) / (x * (x + 1))

/-- C_4 as given by the OEIS formula. -/
noncomputable def C4 : ℝ :=
  (∫ x in Set.Ioc (0 : ℝ) (1 / 2), integrand x)
    + 3 * polylog 4 (1 / 2) - 3 / 8 * polylog 4 (1 / 4)
    - 3 / 4 * Real.log 2 * polylog 3 (1 / 4)
    + (Real.pi ^ 2 - 9 * Real.log 2 ^ 2) / 12 * polylog 2 (1 / 4)
    + 21 * Real.log 2 * polylog 3 1 / 8
    + Real.pi ^ 2 * (Real.log 2 ^ 2 / 24)
    - Real.pi ^ 2 * Real.log 2 * (Real.log 3 / 6)
    + Real.log 2 ^ 3 * Real.log 3 / 2
    - 5 * Real.log 2 ^ 4 / 8

/-- The double sum (1/10) * Sum_{i,j>=1} (-1)^(i+j)/(i*j)^2. -/
noncomputable def doubleSum : ℝ :=
  (1 / 10) * ∑' p : ℕ × ℕ,
    (-1 : ℝ) ^ ((p.1 + 1) + (p.2 + 1)) / ((((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1)) ^ 2)

theorem main : C4 = Real.pi ^ 4 / 1440 ∧ doubleSum = Real.pi ^ 4 / 1440 := by
  sorry

end OMA.S_oeis_a258945
