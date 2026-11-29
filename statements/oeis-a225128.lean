import Mathlib

/-!
# OEIS A225128: numerators of the convolutory inverse of the primes of the form 4m+3

Source: https://oeis.org/A225128
Credit: Sudharsan Rajendiran

Let `q(0), q(1), ... = 3, 7, 11, 19, 23, 31, ...` be the primes of the form 4m+3 and let `b(0), b(1), ...` be their
convolutory inverse, i.e. `Sum b(n) x^n = 1/(Sum q(n) x^n)`. A225128(n) (offset 1, terms
`1, -7, 16, -52, 412, ...`) is the numerator of `b(n-1)`, whose denominator is `3^n`. The entry conjectures that the
ratio of consecutive terms tends to `-1.370819405...`.

Conventions (reading of the conjecture): since `a(n) = 3^n b(n-1)`, the ratio of consecutive
numerators is `3` times the ratio of consecutive terms `b`, and numerically it is the ratio
`b(n+1)/b(n)` of the convolutory inverse that approaches `-1.370819405...` (the numerator ratio approaches about
`-4.11`, which is `3` times that constant). We therefore state the conjecture for `b(n+1)/b(n)`, with the
limit `L` in the interval determined by the displayed digits: `-1.370819406 < L <= -1.370819405`. The primes are
enumerated by `Nat.nth` (0-indexed) and the inverse is the power-series inverse over `ℚ`.
-/

namespace OMA.S_oeis_a225128

/-- The `n`-th prime of the form 4m+3, 0-indexed. -/
noncomputable def q (n : ℕ) : ℕ := Nat.nth (fun p => p.Prime ∧ p % 4 = 3) n

/-- The convolutory inverse `b(n)`: the coefficients of `1/(Sum q(n) x^n)`. -/
noncomputable def b (n : ℕ) : ℚ :=
  PowerSeries.coeff n (PowerSeries.mk fun k => (q k : ℚ))⁻¹

/-- A225128(n) for `n >= 1`: the numerator of `b(n-1)`. -/
noncomputable def a (n : ℕ) : ℤ := (b (n - 1)).num

theorem main :
    ∃ L : ℝ, -1.370819406 < L ∧ L ≤ -1.370819405 ∧
      Filter.Tendsto (fun n : ℕ => ((b (n + 1) / b n : ℚ) : ℝ)) Filter.atTop (nhds L) := by
  sorry

end OMA.S_oeis_a225128
