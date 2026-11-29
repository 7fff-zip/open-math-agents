import Mathlib

/-!
# A387761 conjecture: intersection with A387760

Source: https://oeis.org/A387761

Credit: @max-otc

The conjecture says that the sequences A387761 (k with 64 * 3^k + 1 prime) and A387760 (k with 64 * 3^k - 1 prime) intersect exactly at k = 1 and k = 7.
Both sequences have offset 1, so k ranges over k ≥ 1.
Not stated here: the heuristic remarks about the covering system and the probability of further intersections.
-/

namespace OMA.S_oeis_a387761

/-- k is a term of A387760: 64 * 3^k - 1 is prime. -/
def InA387760 (k : ℕ) : Prop := Nat.Prime (64 * 3 ^ k - 1)

/-- k is a term of A387761: 64 * 3^k + 1 is prime. -/
def InA387761 (k : ℕ) : Prop := Nat.Prime (64 * 3 ^ k + 1)

theorem main : ∀ k : ℕ, 1 ≤ k → (InA387760 k ∧ InA387761 k ↔ k = 1 ∨ k = 7) := by
  sorry

end OMA.S_oeis_a387761
