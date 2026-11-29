import Mathlib

/-!
# OEIS A333092: Taylor polynomials of powers of the Schröder g.f. evaluated at 1

Source: https://oeis.org/A333092
Credit: Sudharsan Rajendiran

A333092(n) (offset 0) is the `n`-th order Taylor polynomial (centered at 0) of `S(x)^(3 n)` evaluated at
`x = 1`, where `S(x) = (1 - x - sqrt(1 - 6x + x^2))/(2x)` is the o.g.f. of the large Schröder numbers
A006318; that is, `a(n)` is the sum of the coefficients of `x^0, ..., x^n` in `S(x)^(3 n)`.
Peter Bala conjectured (Mar 2020) the supercongruences `a(n p^k) = a(n p^(k-1)) (mod p^(3k))` for all
primes `p >= 5` and positive integers `n` and `k`. (The entry also conjectures the same for every
multiplier `m` in `S(x)^(m n)`; here we state only the case `m = 3` of this sequence; see
A333090 (m = 1) and A333091 (m = 2).)

Conventions: `schroeder n = Sum_{k=0..n} C(n+k, n-k) catalan(k)` is the `n`-th large Schröder
number (1, 2, 6, 22, 90, ...), `S` is the formal power series over `ℤ` with these coefficients,
and the congruence is stated as divisibility in `ℤ`.
-/

namespace OMA.S_oeis_a333092

/-- The `n`-th large Schröder number A006318(n) `= Sum_{k=0..n} C(n+k, n-k) catalan(k)`. -/
def schroeder (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (n + 1), (n + k).choose (n - k) * catalan k

/-- The o.g.f. `S(x)` of the large Schröder numbers, as a formal power series over `ℤ`. -/
noncomputable def S : PowerSeries ℤ := PowerSeries.mk fun n => (schroeder n : ℤ)

/-- A333092(n): the sum of the coefficients of `x^0, ..., x^n` in `S(x)^(3 n)`. -/
noncomputable def a (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (n + 1), PowerSeries.coeff k (S ^ (3 * n))

theorem main :
    ∀ p n k : ℕ, p.Prime → 5 ≤ p → 1 ≤ n → 1 ≤ k →
      (p : ℤ) ^ (3 * k) ∣ a (n * p ^ k) - a (n * p ^ (k - 1)) := by
  sorry

end OMA.S_oeis_a333092
