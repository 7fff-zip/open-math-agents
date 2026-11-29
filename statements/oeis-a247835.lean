import Mathlib.Data.Nat.Prime.Nth

/-!
# A247835: Prime cubes in the sequence A247834

Source: https://oeis.org/A247835 (Vladimir Shevelev)
Interval criterion: https://oeis.org/A247834
Credit: @Alienchisel

The conjecture says that every prime cube except 3^3 occurs in A247834.
For consecutive primes p and q, the criterion in A247834 is that the
closed interval [p * sqrt(p), p * sqrt(q)] contains a prime. Squaring its
nonnegative endpoints gives the natural-number inequalities below.
Mathlib indexes the primes from zero, so index 1 is the prime 3.
-/

namespace OMA.S_oeis_a247835

theorem main :
    ∀ n : ℕ,
      let p := Nat.nth Nat.Prime n
      let q := Nat.nth Nat.Prime (n + 1)
      (∃ r : ℕ, r.Prime ∧ p ^ 3 ≤ r ^ 2 ∧ r ^ 2 ≤ p ^ 2 * q) ↔ n ≠ 1 := by
  sorry

end OMA.S_oeis_a247835
