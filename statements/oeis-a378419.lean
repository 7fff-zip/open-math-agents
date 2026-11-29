import Mathlib

/-!
# OEIS A378419

Positive integers in A376842, sorted according to their appearance in that sequence.

Conjecture:
The list is complete and thus the sequence has exactly 21 terms.
-/

namespace OMA.S_oeis_a378419

/-- The 21 terms of A378419 indexed from 1, with zero marking the end. -/
def a (n : ℕ) : ℕ :=
  if n ∈ Finset.Icc 1 21 then
    [0, 8, 46, 6248, 5, 4268, 2684, 6842, 2, 4, 64, 28, 2486, 4862, 8426, 82, 6, 8624, 9, 3971, 7931, 19].getD n 0
  else 0

theorem main : ∀ n : ℕ, 22 ≤ n → a n = 0 := by
  sorry

end OMA.S_oeis_a378419
