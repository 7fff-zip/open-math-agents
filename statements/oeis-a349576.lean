import Mathlib

/-!
# OEIS A349576: not eventually periodic

Source: https://oeis.org/A349576

Credit: @max-otc

Claim: the sequence a(1)=1, a(2)=5, a(n) = (a(n-1)+a(n-2))/gcd(a(n-1),a(n-2)) + 1 is not periodic.
Convention: offset 1. Periodic is read as eventually periodic (some N and p > 0 with a(n+p) = a(n) for all n ≥ N).
Pure periodicity from n = 1 would be trivial, since a(n) ≥ 2 for n ≥ 3 and so a(1) = 1 never recurs.
Not stated here: the remark that the analogous sequences with a(2) = 1, 2, 3, 4 are periodic.
-/

namespace OMA.S_oeis_a349576

/-- Pair of consecutive terms (a(k+1), a(k+2)), starting from (1, 5). -/
def pair : ℕ → ℕ × ℕ
  | 0 => (1, 5)
  | n + 1 => ((pair n).2, ((pair n).2 + (pair n).1) / Nat.gcd (pair n).2 (pair n).1 + 1)

/-- The sequence a(n) for n ≥ 1 (offset 1); the value at 0 is a junk value. -/
def a (n : ℕ) : ℕ := (pair (n - 1)).1

theorem main : ¬ ∃ N p : ℕ, 0 < p ∧ ∀ n, N ≤ n → a (n + p) = a n := by
  sorry

end OMA.S_oeis_a349576
