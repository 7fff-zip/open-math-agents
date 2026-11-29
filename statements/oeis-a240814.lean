import Mathlib

/-!
# OEIS A240814: first nonexisting index of a Hofstadter-type meta-Fibonacci sequence

Source: https://oeis.org/A240814
Credit: Sudharsan Rajendiran

For n >= 2, consider f(1) = ... = f(n) = 1 and f(k) = f(k - f(k-2)) + f(k - f(k-n)) for k > n.
A240814(n) is the index of the first nonexisting term of this sequence if it is finite, or 0 if it is
infinite. The value a(4) = 0 is only a conjecture (N. J. A. Sloane, Apr 2014); that is, for n = 4
the sequence is conjectured to be defined for all k.

Conventions: a term f(k) exists when both indices k - f(k-2) and k - f(k-4) are at least 1 and the
terms there exist. We state a(4) = 0 as the existence of a total function `f : ℕ → ℕ` with
f(1) = f(2) = f(3) = f(4) = 1 and, for every k >= 5, f(k-2) < k, f(k-4) < k and the recurrence.
Since all such values are positive, the recursion only refers to earlier indices, so such an `f`
agrees with the meta-Fibonacci sequence on all indices k >= 1 (f(0) is unconstrained and unused).
-/

namespace OMA.S_oeis_a240814

/-- The meta-Fibonacci sequence with n = 4 is defined for every index k >= 1. -/
def InfiniteForFour : Prop :=
  ∃ f : ℕ → ℕ, (∀ i : ℕ, 1 ≤ i → i ≤ 4 → f i = 1) ∧
    ∀ k : ℕ, 5 ≤ k → f (k - 2) < k ∧ f (k - 4) < k ∧
      f k = f (k - f (k - 2)) + f (k - f (k - 4))

theorem main : InfiniteForFour := by
  sorry

end OMA.S_oeis_a240814
