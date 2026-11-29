import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Set.Finite.Basic

/-!
# Infinitely many decreases in the distance from `n!` to the next square

A068869 is the least nonnegative integer that makes `n!` a square when added
to it. A182278 conjectures that this distance decreases at infinitely many
indices. The comparison begins at `n = 2` since A068869 starts at `n = 1`.
See https://oeis.org/A182278 and https://oeis.org/A068869.
-/

namespace OMA.S_oeis_a182278

/-- Since `n!` is positive, `1 + floor(sqrt(n! − 1))` is its ceiling square root. -/
def squareGap (n : ℕ) : ℕ :=
  (Nat.sqrt (n.factorial - 1) + 1) ^ 2 - n.factorial

theorem main : Set.Infinite {n : ℕ | 2 ≤ n ∧ squareGap n < squareGap (n - 1)} := by
  sorry

end OMA.S_oeis_a182278
