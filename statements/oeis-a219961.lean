import Mathlib

/-!
# A219961: 1 appears infinitely often among the first differences of A219960

Source: https://oeis.org/A219961

Credit: @max-otc

Claim: the first differences of A219960 (numbers that never reach zero under
x -> ceil(sqrt x) * (ceil(sqrt x)^2 - x)) equal 1 for infinitely many indices n.
Conventions: offset 1, so a 1 is the first term of A219960 and A219961(n) = a (n+1) - a n for n ≥ 1.
The ceiling of the square root is computed as Nat.sqrt (x-1) + 1 for x ≥ 1, and as 0 for x = 0.
Not stated here: the comparison with A219552 (the 'very few appearances' remark).
-/

namespace OMA.S_oeis_a219961

/-- ceil(sqrt x) for natural x. -/
def csqrt (x : ℕ) : ℕ := if x = 0 then 0 else Nat.sqrt (x - 1) + 1

/-- The iteration map x -> ceil(sqrt x) * (ceil(sqrt x)^2 - x). -/
def step (x : ℕ) : ℕ := csqrt x * (csqrt x ^ 2 - x)

/-- Predicate: x never reaches zero under repeated iteration of step. -/
def NeverZero (x : ℕ) : Prop := ∀ k : ℕ, step^[k] x ≠ 0

/-- A219960 with offset 1: the n-th number that never reaches zero. -/
noncomputable def a (n : ℕ) : ℕ := Nat.nth NeverZero (n - 1)

theorem main : {n : ℕ | 1 ≤ n ∧ a (n + 1) - a n = 1}.Infinite := by
  sorry

end OMA.S_oeis_a219961
