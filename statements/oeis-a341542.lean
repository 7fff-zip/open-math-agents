import Mathlib

/-!
# A341542: numbers enclosed by four primes on the square spiral

Source: https://oeis.org/A341542
Credit: @max-otc

Claim: the sequence of numbers n on the square spiral (1 at the centre) whose four orthogonal neighbours are all prime is infinite.
Conventions: the spiral starts with 1 at (0,0) and runs right, up, left, down, with segment lengths 1,1,2,2,3,3,... The set does not depend on the turning direction. The neighbours of n are the numbers at L1-distance 1.
Not stated here: the remark that this conjecture would imply the twin prime conjecture.
-/

namespace OMA.S_oeis_a341542

/-- Unit vector of segment number j (right, up, left, down cyclically). -/
def vec (j : ℕ) : ℤ × ℤ :=
  if j % 4 = 0 then (1, 0) else if j % 4 = 1 then (0, 1)
  else if j % 4 = 2 then (-1, 0) else (0, -1)

/-- Index (0-based step) at which segment j starts; segment i has length i/2+1. -/
def start (j : ℕ) : ℕ := ∑ i ∈ Finset.range j, (i / 2 + 1)

/-- Segment number containing step s (the step from number s+1 to s+2). -/
def seg (s : ℕ) : ℕ := ((Finset.range (s + 1)).filter (fun j => start j ≤ s)).card - 1

/-- Position of the number n ≥ 1 on the spiral, with 1 at the origin. -/
def pos (n : ℕ) : ℤ × ℤ := ∑ s ∈ Finset.range (n - 1), vec (seg s)

/-- n is enclosed by four primes: every number adjacent to n on the spiral is prime. -/
def Enclosed (n : ℕ) : Prop :=
  ∀ m : ℕ, 1 ≤ m →
    |(pos m).1 - (pos n).1| + |(pos m).2 - (pos n).2| = 1 → Nat.Prime m

theorem main : Set.Infinite {n : ℕ | 1 ≤ n ∧ Enclosed n} := by
  sorry

end OMA.S_oeis_a341542
