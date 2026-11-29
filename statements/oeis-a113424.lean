import Mathlib

/-!
# OEIS A113424: a(n) = (6n)!/((3n)! (2n)! n!)

Source: https://oeis.org/A113424
Credit: Sudharsan Rajendiran

Peter Bala observed (Feb 28 2020) that `a(n) = [x^n] F(x)^(60n)` for a power series
`F(x) = 1 + x + 56x^2 + 7355x^3 + 1290319x^4 + ...` which appears to have integer coefficients, and
conjectured that for every `k >= 1` the sequence `b_k(n) := [x^n] F(x)^(k n)` satisfies the
supercongruences `b_k(n p^j) = b_k(n p^(j-1)) (mod p^(3j))` for all primes `p >= 7` and positive
integers `n` and `j` (the same supercongruences that `a` itself satisfies for `p >= 5`). We state both
parts of this conjecture as a conjunction.

Conventions: `F` is any power series over `ℚ` with constant term `1` and `[x^n] F^(60n) = a(n)` for
all `n`; such an `F` exists and is unique, since `[x^n] F^(60n)` equals `60 n f_n` plus a polynomial
in `f_1, ..., f_(n-1)`. Integrality is `∃ z : ℤ, [x^n] F = z`; a congruence modulo `p^(3j)` is stated as
the difference being `p^(3j)` times an integer.
-/

namespace OMA.S_oeis_a113424

/-- A113424(n) = (6n)!/((3n)! (2n)! n!) (an exact division). -/
def a (n : ℕ) : ℕ :=
  (6 * n).factorial / ((3 * n).factorial * (2 * n).factorial * n.factorial)

/-- `b_k(n) = [x^n] F(x)^(k n)`. -/
noncomputable def b (F : PowerSeries ℚ) (k n : ℕ) : ℚ :=
  PowerSeries.coeff n (F ^ (k * n))

theorem main : ∀ F : PowerSeries ℚ, PowerSeries.constantCoeff F = 1 →
    (∀ n : ℕ, PowerSeries.coeff n (F ^ (60 * n)) = (a n : ℚ)) →
    (∀ n : ℕ, ∃ z : ℤ, PowerSeries.coeff n F = (z : ℚ)) ∧
      ∀ k p n j : ℕ, 1 ≤ k → p.Prime → 7 ≤ p → 1 ≤ n → 1 ≤ j →
        ∃ z : ℤ, b F k (n * p ^ j) - b F k (n * p ^ (j - 1)) = ((p : ℚ) ^ (3 * j)) * (z : ℚ) := by
  sorry

end OMA.S_oeis_a113424
