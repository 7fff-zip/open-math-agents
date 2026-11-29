import Mathlib

/-!
# OEIS A284597: Existence of every exact length of nondecreasing divisor counts

Source: https://oeis.org/A284597

The source partitions the divisor counts at strict drops.
A run is maximal on both sides, except that it can begin at 1.
-/

namespace OMA.S_oeis_a284597

def divisorCount (n : ℕ) : ℕ :=
  n.divisors.card

def IsRun (start length : ℕ) : Prop :=
  0 < start ∧ 0 < length ∧
    (start = 1 ∨ divisorCount start < divisorCount (start - 1)) ∧
    (∀ i < length - 1, divisorCount (start + i) ≤ divisorCount (start + i + 1)) ∧
    divisorCount (start + length) < divisorCount (start + length - 1)

theorem main :
    ∀ n : ℕ, 0 < n → ∃ m : ℕ, IsRun m n := by
  sorry

end OMA.S_oeis_a284597
