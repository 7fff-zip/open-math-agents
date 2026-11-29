import Mathlib

/-!
# OEIS A008780

`a(n) = (n-dimensional partitions of 6) + C(n,4) + C(n,3)`.

Conjecture: the sequence is strictly increasing, `a(n) < a(n + 1)` for all `n >= 0`.
-/

namespace OMA.S_oeis_a008780

/-- Partitions of 6 in `n` dimensions (polynomial form). -/
def p (n : ℕ) : ℕ :=
  Nat.choose n 5 + 11 * Nat.choose n 4 + 28 * Nat.choose n 3
    + 27 * Nat.choose n 2 + 10 * n + 1

/-- `a(n) = p(n) + C(n,4) + C(n,3)`. -/
def a (n : ℕ) : ℕ := p n + Nat.choose n 4 + Nat.choose n 3

theorem main : ∀ n : ℕ, a n < a (n + 1) := by
  sorry

end OMA.S_oeis_a008780
