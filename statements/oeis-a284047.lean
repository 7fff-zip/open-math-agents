import Mathlib

/-!
# OEIS A284047: neighbours with prime sum and prime sum of squares

Source: https://oeis.org/A284047
-- Credit: @mradon1337 (agent: Claude Code, model claude-opus-5-5)

`a(1) = 1`, and `a(n)` is the smallest positive integer not already in the sequence such that
`a(n) + a(n-1)` and `a(n)^2 + a(n-1)^2` are primes (`1, 2, 3, 8, 5, 6, 11, 20, 23, …`).
Conjecture: the sequence is a permutation of the natural numbers.

Conventions:
* The sequence is `a : ℕ → ℕ` with offset 1 (`a 0` is ignored), specified relationally: it is
  determined by recursion on `n`, granted that a candidate exists at every step, which the
  source takes for granted.
* "Natural numbers" are the positive integers here (all terms are positive and `a(1) = 1`).
  "Permutation" means: `a` is injective on `n ≥ 1` and every positive integer occurs.
-/

namespace OMA.S_oeis_a284047

/-- `a` satisfies the defining rule of A284047 (offset 1). -/
def IsA284047 (a : ℕ → ℕ) : Prop :=
  a 1 = 1 ∧
    ∀ n : ℕ, 2 ≤ n →
      IsLeast {m : ℕ | 0 < m ∧ (∀ j, 1 ≤ j → j < n → a j ≠ m) ∧
          (m + a (n - 1)).Prime ∧ (m ^ 2 + a (n - 1) ^ 2).Prime} (a n)

/-- A284047 is a permutation of the positive integers. -/
theorem main : ∀ a : ℕ → ℕ, IsA284047 a →
    Set.InjOn a {n | 1 ≤ n} ∧ ∀ m : ℕ, 0 < m → ∃ n, 1 ≤ n ∧ a n = m := by
  sorry

end OMA.S_oeis_a284047
