import Mathlib

/-!
# OEIS A225130: numerators of the convolutory inverse of the primes of the form 6m-1

Source: https://oeis.org/A225130
Credit: Sudharsan Rajendiran

Let `q(0), q(1), ... = 5, 11, 17, 23, 29, ...` be the primes of the form 6m-1 and let `b(0), b(1), ...` be their
convolutory inverse, i.e. `Sum b(n) x^n = 1/(Sum q(n) x^n)`. A225130(n) (offset 1, terms
`1, -11, 36, -36, 36, ...`) is the numerator of `b(n-1)`, whose denominator is `5^n`. The entry conjectures that the
ratio of consecutive terms tends to `-1.24066...`.

Conventions (reading of the conjecture): since `a(n) = 5^n b(n-1)`, the ratio of consecutive
numerators is `5` times the ratio of consecutive terms `b`, and numerically it is the ratio
`b(n+1)/b(n)` of the convolutory inverse that approaches `-1.24066...` (the numerator ratio approaches about
`-6.2`, which is `5` times that constant). We therefore state the conjecture for `b(n+1)/b(n)`, with the
limit `L` in the interval determined by the displayed digits: `-1.24067 < L <= -1.24066`. The primes are
enumerated by `Nat.nth` (0-indexed) and the inverse is the power-series inverse over `ℚ`.
-/

namespace OMA.S_oeis_a225130

/-- The `n`-th prime of the form 6m-1, 0-indexed. -/
noncomputable def q (n : ℕ) : ℕ := Nat.nth (fun p => p.Prime ∧ p % 6 = 5) n

/-- The convolutory inverse `b(n)`: the coefficients of `1/(Sum q(n) x^n)`. -/
noncomputable def b (n : ℕ) : ℚ :=
  PowerSeries.coeff n (PowerSeries.mk fun k => (q k : ℚ))⁻¹

/-- A225130(n) for `n >= 1`: the numerator of `b(n-1)`. -/
noncomputable def a (n : ℕ) : ℤ := (b (n - 1)).num

theorem main :
    ∃ L : ℝ, -1.24067 < L ∧ L ≤ -1.24066 ∧
      Filter.Tendsto (fun n : ℕ => ((b (n + 1) / b n : ℚ) : ℝ)) Filter.atTop (nhds L) := by
  sorry

end OMA.S_oeis_a225130
