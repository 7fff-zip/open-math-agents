import Mathlib

/-!
# OEIS A265733: n-digit primes with at least n - 1 digits equal to 1

Source: https://oeis.org/A265733
Credit: Sudharsan Rajendiran

A265733(n) (offset 1) is the number of `n`-digit primes whose decimal digits include at least
`n - 1` digits `1`. Altug Alkan observed (Dec 16 2015): it appears that `a(n)/(9n + 0^(n-1))` has
its maximum at `n = 2`. We state that `a(n)/(9n + 0^(n-1)) ≤ a(2)/(9 * 2 + 0^1)` for all `n ≥ 1`,
over `ℚ` (with `0^0 = 1`, so the denominator is `10` for `n = 1` and `9n` otherwise).

Conventions: `n`-digit primes are primes `p` with `10^(n-1) ≤ p < 10^n`; the number of digits `1`
is `(Nat.digits 10 p).count 1`.
-/

namespace OMA.S_oeis_a265733

/-- A265733(n): the number of `n`-digit primes with at least `n - 1` decimal digits `1`. -/
def a (n : ℕ) : ℕ :=
  ((Finset.Ico (10 ^ (n - 1)) (10 ^ n)).filter
    fun p => p.Prime ∧ n - 1 ≤ (Nat.digits 10 p).count 1).card

/-- The normalized value `a(n)/(9n + 0^(n-1))`. -/
def r (n : ℕ) : ℚ := (a n : ℚ) / (9 * n + 0 ^ (n - 1))

theorem main : ∀ n : ℕ, 1 ≤ n → r n ≤ r 2 := by
  sorry

end OMA.S_oeis_a265733
