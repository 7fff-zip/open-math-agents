import Mathlib

/-!
# A385431: leading digit of the prime zeta function, conjecture a(n) = first digit of 5^n

Source: https://oeis.org/A385431
Credit: @max-otc

Claim: for all n ≥ 10, the leading decimal digit of P(n) = ∑_{p prime} 1/p^n equals the leading digit of 5^n (a(n) = A111395(n)).
Conventions: a(n) is defined for n ≥ 2 as floor(P(n) / 10^floor(log_10 P(n))). The leading digit of 5^n is the last entry of Nat.digits 10 (5^n), since digits are listed least significant first.
-/

namespace OMA.S_oeis_a385431

/-- The prime zeta function at n: the sum of 1/p^n over all primes p. -/
noncomputable def primeZeta (n : ℕ) : ℝ := ∑' p : Nat.Primes, (1 : ℝ) / ((p : ℕ) : ℝ) ^ n

/-- A385431: the most significant digit of P(n), computed as floor(x / 10^floor(log_10 x)). -/
noncomputable def a (n : ℕ) : ℕ :=
  ⌊primeZeta n / (10 : ℝ) ^ (⌊Real.logb 10 (primeZeta n)⌋)⌋₊

/-- The leading decimal digit of 5^n (A111395). -/
def leadDigit5 (n : ℕ) : ℕ := (Nat.digits 10 (5 ^ n)).getLastD 0

theorem main : ∀ n : ℕ, 10 ≤ n → a n = leadDigit5 n := by
  sorry

end OMA.S_oeis_a385431
