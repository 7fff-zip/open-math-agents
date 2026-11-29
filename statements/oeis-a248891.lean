import Mathlib

/-!
# OEIS A248891 conjecture: decreasing n-th roots of lesser twin primes

Source: https://oeis.org/A248891

Credit: @max-otc

Claim: for every positive integer n, A001359(n+1)^(1/(n+1)) < A001359(n)^(1/n), where A001359 is the sequence of lesser twin primes (offset 1).
Conventions: A001359(n) = Nat.nth of the twin-prime predicate at index n-1. Since Nat.nth returns 0 beyond a finite set, the statement also includes the infinitude of lesser twin primes, which the source says is equivalent to the conjecture.
Not stated here: the consequence that a(n) is positive for every n.
-/

namespace OMA.S_oeis_a248891

/-- A001359: the n-th lesser of twin primes, for n ≥ 1 (offset 1). -/
noncomputable def lesserTwin (n : ℕ) : ℕ :=
  Nat.nth (fun p => Nat.Prime p ∧ Nat.Prime (p + 2)) (n - 1)

theorem main :
    {p : ℕ | Nat.Prime p ∧ Nat.Prime (p + 2)}.Infinite ∧
    ∀ n : ℕ, 1 ≤ n →
      ((lesserTwin (n + 1) : ℕ) : ℝ) ^ ((1 : ℝ) / ((n : ℝ) + 1)) <
      ((lesserTwin n : ℕ) : ℝ) ^ ((1 : ℝ) / (n : ℝ)) := by
  sorry

end OMA.S_oeis_a248891
