import Mathlib

/-!
# OEIS A071561: numbers with no middle divisors, limit conjecture

Source: https://oeis.org/A071561

Credit: @max-otc

Claim: lim_{n->oo} a(n)/n = 4/3, where a(n) is the n-th positive integer with no middle divisors.
Conventions: offset 1. A middle divisor d of k satisfies sqrt(k/2) <= d < sqrt(2k), written as k <= 2 d^2 and d^2 < 2 k.
a(n) = Nat.nth NoMiddle (n-1), and the limit is taken in ℝ.
Not stated here: the comment that numerical evidence suggests the limit is smaller than 4/3 (A071540).
-/

namespace OMA.S_oeis_a071561

/-- k is positive and has no middle divisor d (sqrt(k/2) <= d < sqrt(2k)). -/
def NoMiddle (k : ℕ) : Prop :=
  0 < k ∧ ∀ d ∈ k.divisors, ¬ (k ≤ 2 * d ^ 2 ∧ d ^ 2 < 2 * k)

instance : DecidablePred NoMiddle := fun k => by
  unfold NoMiddle; infer_instance

/-- The OEIS sequence A071561 with offset 1. -/
noncomputable def a (n : ℕ) : ℕ := Nat.nth NoMiddle (n - 1)

theorem main : Filter.Tendsto (fun n : ℕ => (a n : ℝ) / (n : ℝ)) Filter.atTop (nhds (4 / 3)) := by
  sorry

end OMA.S_oeis_a071561
