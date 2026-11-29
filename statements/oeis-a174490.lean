import Mathlib

/-!
# A174490: Numerators and denominators of exp(∑_{m≥1} x^m / (m · 2^(m^2)))

Source: https://oeis.org/A174490

OEIS A174490 gives the numerator in the coefficient of `x^n` in
`exp(∑_{m≥1} x^m / (m * 2^(m^2)))`, with the conjecture:
"Denominators are A174491(n) = 2^(n^2) * A006519(n) where A006519(n) = highest
power of 2 dividing n [conjecture]."

Here `A006519(n) = 2 ^ (padicValNat 2 n)` for `n ≥ 1`.
-/

namespace OMA.S_oeis_a174490

open PowerSeries

/-- The exponent formal power series `∑_{m≥1} x^m / (m * 2^(m^2))`. -/
noncomputable def logSeries : PowerSeries ℚ :=
  mk fun m => if m = 0 then 0 else 1 / ((m : ℚ) * 2 ^ (m ^ 2))

/-- The formal power series `exp(∑_{m≥1} x^m / (m * 2^(m^2)))`. -/
noncomputable def expSeries : PowerSeries ℚ :=
  (PowerSeries.exp ℚ).subst logSeries

/-- Highest power of 2 dividing `n` (OEIS A006519 for `n ≥ 1`). -/
def A006519 (n : ℕ) : ℕ := 2 ^ padicValNat 2 n

/-- Conjecture from OEIS A174490: for every `n ≥ 1`, the denominator (in lowest terms)
of the coefficient of `x^n` in `exp(∑_{m≥1} x^m / (m * 2^(m^2)))` equals
`2^(n^2) * A006519(n)`. -/
theorem main : ∀ n : ℕ, 1 ≤ n →
    (coeff n expSeries).den = 2 ^ (n ^ 2) * A006519 n := by
  sorry

end OMA.S_oeis_a174490
