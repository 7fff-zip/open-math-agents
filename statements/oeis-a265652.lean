import Mathlib

/-!
# OEIS A265652: sum of the union of the divisors of n and k

Source: https://oeis.org/A265652
Credit: Sudharsan Rajendiran

A265652 is the triangle `T(n, k)` (`1 ≤ k ≤ n`) giving the sum of the elements of the union of the
set of divisors of `n` and the set of divisors of `k`. The entry asks: does every positive integer
except 2 and 5 occur in this triangle? We state the affirmative answer suggested by the entry (it
notes that a strong form of Goldbach's conjecture would give every odd integer except 5, via
`T(p, q) = p + q + 1`).

Conventions: `T n k = ∑ d ∈ n.divisors ∪ k.divisors, d`; a value occurs when it equals `T n k` for some
`1 ≤ k ≤ n`.
-/

namespace OMA.S_oeis_a265652

/-- A265652: `T(n, k)`, the sum of the union of the divisors of `n` and of `k`. -/
def T (n k : ℕ) : ℕ :=
  ∑ d ∈ n.divisors ∪ k.divisors, d

theorem main :
    ∀ m : ℕ, 0 < m → m ≠ 2 → m ≠ 5 → ∃ n k : ℕ, 1 ≤ k ∧ k ≤ n ∧ T n k = m := by
  sorry

end OMA.S_oeis_a265652
