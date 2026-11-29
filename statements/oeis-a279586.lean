import Mathlib

/-!
# OEIS A279586: continued fraction conjecture for the generating function

Source: https://oeis.org/A279586

Credit: @max-otc

The g.f. of A279586 is (sum_{n>=0} floor((n+1) r^2) x^n) / (sum_{n>=0} floor((n+1) r) x^n), r the golden ratio.
Conjecture (Gutkovskiy): this equals 1 + 1/(1 + x/(1 + x/(1 + x^2/(1 + x^3/(1 + x^5/(1 + ...)))))),
with numerators x^Fibonacci(k), k = 1, 2, 3, ... (Nat.fib 1 = 1, Nat.fib 2 = 1, Nat.fib 3 = 2, ...).
Formalised in PowerSeries over ℚ: the truncations of the continued fraction stabilise coefficientwise (x-adic limit) to the g.f.
Not stated here: nothing; offset is 0 and all coefficients are covered.
-/

namespace OMA.S_oeis_a279586

/-- Truncated continued fraction tail: `T m k = 1 + x^(fib k) / T (m-1) (k+1)`, with `T 0 k = 1`. -/
noncomputable def T : ℕ → ℕ → PowerSeries ℚ
  | 0, _ => 1
  | m + 1, k => 1 + PowerSeries.X ^ (Nat.fib k) * (T m (k + 1))⁻¹

/-- Numerator series with coefficients floor((n+1) r^2). -/
noncomputable def num : PowerSeries ℚ :=
  PowerSeries.mk fun n => ((⌊((n : ℝ) + 1) * Real.goldenRatio ^ 2⌋₊ : ℕ) : ℚ)

/-- Denominator series with coefficients floor((n+1) r). -/
noncomputable def den : PowerSeries ℚ :=
  PowerSeries.mk fun n => ((⌊((n : ℝ) + 1) * Real.goldenRatio⌋₊ : ℕ) : ℚ)

theorem main : ∀ n : ℕ, ∃ M : ℕ, ∀ N : ℕ, M ≤ N →
    PowerSeries.coeff n (1 + (T N 1)⁻¹) = PowerSeries.coeff n (num * den⁻¹) := by
  sorry

end OMA.S_oeis_a279586
