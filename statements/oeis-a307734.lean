import Mathlib

/-!
# Adjusted frequency depths of factorials

OEIS A307734 asks whether infinitely many depths occur among the factorials of positive
integers. Its entry at depth `n` is the least positive `k` whose factorial has that depth,
with value zero when there is no such `k`. The entries at depths 0 through 5 are 1, 2, 0,
3, 4 and 5.

Source: https://oeis.org/A307734
Prime-exponent transformation: https://oeis.org/A181819
-/

namespace OMA.S_oeis_a307734

/-- Replace each prime power `p^e` in the factorization by the `e`-th prime, with `2`
counted as the first prime. -/
noncomputable def frequencyStep (m : ℕ) : ℕ :=
  ∏ p ∈ m.primeFactors, Nat.nth Nat.Prime (m.factorization p - 1)

/-- The depth of 1 is zero. For `m > 1` the depth is one plus the first iteration at
which a prime is reached, so primes have depth one. -/
def hasDepth (m n : ℕ) : Prop :=
  (m = 1 ∧ n = 0) ∨ (1 < m ∧ ∃ j : ℕ, n = j + 1 ∧ (frequencyStep^[j] m).Prime ∧
    ∀ i < j, ¬ (frequencyStep^[i] m).Prime)

noncomputable def term (n : ℕ) : ℕ := sInf {k : ℕ | 0 < k ∧ hasDepth k.factorial n}

theorem main : {n : ℕ | term n ≠ 0}.Infinite := by
  sorry

end OMA.S_oeis_a307734
