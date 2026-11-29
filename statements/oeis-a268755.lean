import Mathlib

/-!
# OEIS A268755: working set sequence, pair conjecture

Source: https://oeis.org/A268755
Credit: @max-otc

Claim: every pair of nonnegative integers (x, y) other than (1, 1) appears as consecutive entries, i.e. a(i) = x and a(i+1) = y for some i ≥ 1.
Conventions: offset 1, a(1) = 0. If a(n) occurred earlier, a(n+1) is the number of distinct values among a(m..n), where m is the largest earlier index with a(m) = a(n). Otherwise a(n+1) = 0.
The value a 0 is a junk placeholder and is not used (i ≥ 1).
-/

namespace OMA.S_oeis_a268755

/-- Next term, given the list of terms so far in reverse order (head is the latest term). -/
def next : List ℕ → ℕ
  | [] => 0
  | x :: rest =>
      if x ∈ rest then (x :: rest.take (rest.idxOf x + 1)).toFinset.card else 0

/-- `build n` is the list a(n+1), a(n), ..., a(1) (latest first). -/
def build : ℕ → List ℕ
  | 0 => [0]
  | n + 1 => next (build n) :: build n

/-- The sequence a(n) for n ≥ 1 (offset 1); a 0 is a junk value. -/
def a (n : ℕ) : ℕ := (build (n - 1)).headD 0

theorem main : ∀ x y : ℕ, (x, y) ≠ (1, 1) → ∃ i : ℕ, 1 ≤ i ∧ a i = x ∧ a (i + 1) = y := by
  sorry

end OMA.S_oeis_a268755
