import Mathlib

/-!
# Lagarias' conjecture on primitive cycles of the 3x+k map

Source: https://oeis.org/A226607

Credit: @max-otc

Claim: for every positive integer k coprime to 6, the map T_k (x/2 if x is even, (3x+k)/2 if x is odd) has at least one primitive cycle of positive integers, and it has only finitely many primitive cycles.
Conventions: a cycle is primitive if all its elements are coprime to k. The statement is phrased through periodic points, i.e. positive x with T_k^[n] x = x for some n > 0 and every iterate coprime to k. Since each cycle is finite, there are finitely many primitive cycles iff there are finitely many such points, and at least one cycle exists iff the set is nonempty.
-/

namespace OMA.S_oeis_a226607

/-- The 3x+k map on naturals: x/2 for even x, (3x+k)/2 for odd x. -/
def T (k x : ℕ) : ℕ := if x % 2 = 0 then x / 2 else (3 * x + k) / 2

/-- x is a positive element of a primitive cycle of T_k: periodic, with all iterates coprime to k. -/
def PrimPeriodic (k x : ℕ) : Prop :=
  0 < x ∧ (∃ n : ℕ, 0 < n ∧ (T k)^[n] x = x) ∧ ∀ i : ℕ, Nat.Coprime ((T k)^[i] x) k

theorem main : ∀ k : ℕ, 0 < k → Nat.Coprime k 6 →
    {x : ℕ | PrimPeriodic k x}.Nonempty ∧ {x : ℕ | PrimPeriodic k x}.Finite := by
  sorry

end OMA.S_oeis_a226607
