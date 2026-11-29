import Mathlib

/-!
# A126769: every prime q > 3 as a sum of squares with prime sum of fourth powers

Source: https://oeis.org/A126769
Credit: @max-otc

Conjecture (Tomas Xordan): every prime q > 3 can be written nontrivially as a sum of two or more
squares q = Σ k_i^2 (k_i positive integers) such that Σ k_i^4 is also prime.
Conventions: the summands form a list of positive integers of length at least 2.
'Nontrivial' is read as: not all k_i equal 1, i.e. some k_i > 1 (the all-ones sum is the trivial case).
Not stated here: the illustrative easy case about the sequence terms (it is not a separate claim).
-/

namespace OMA.S_oeis_a126769

/-- Every prime q > 3 is a sum of at least two positive squares, not all equal to 1,
such that the sum of the fourth powers of the roots is prime. -/
theorem main : ∀ q : ℕ, q.Prime → 3 < q →
    ∃ l : List ℕ, 2 ≤ l.length ∧ (∀ k ∈ l, 1 ≤ k) ∧ (∃ k ∈ l, 1 < k) ∧
      (l.map (fun k => k ^ 2)).sum = q ∧ ((l.map (fun k => k ^ 4)).sum).Prime := by
  sorry

end OMA.S_oeis_a126769
