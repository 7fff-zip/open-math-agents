import Mathlib

/-!
# OEIS A226727: places n where A225867(n) = 5

Source: https://oeis.org/A226727
Credit: Sudharsan Rajendiran

A225867(n) (offset 6) is the maximum over 2 <= k <= (n-2)/2 of the number of divisors d > 1 of
n + k with k | n + d. A226727 lists, in increasing order, the n with A225867(n) = 5. Vladimir
Shevelev conjectured (Jun 2013) that the proportion of primes among the first N terms tends to 1.

Conventions: the terms are enumerated with `Nat.nth` (0-indexed, so the OEIS a(i+1) is `a i`);
the proportion among the first N terms is the number of i < N with `a i` prime, divided by N.
-/

namespace OMA.S_oeis_a226727

/-- A225867(n) = max over 2 <= k <= (n-2)/2 of #{d > 1 : d | n + k, k | n + d}. -/
def A225867 (n : ℕ) : ℕ :=
  (Finset.Icc 2 ((n - 2) / 2)).sup
    (fun k => ((n + k).divisors.filter (fun d => 1 < d ∧ k ∣ n + d)).card)

/-- The (i+1)-st term of A226727: the (i+1)-st n >= 6 with A225867(n) = 5. -/
noncomputable def a (i : ℕ) : ℕ := Nat.nth (fun n => 6 ≤ n ∧ A225867 n = 5) i

theorem main :
    Filter.Tendsto
      (fun N : ℕ => (((Finset.range N).filter (fun i => (a i).Prime)).card : ℝ) / N)
      Filter.atTop (nhds 1) := by
  sorry

end OMA.S_oeis_a226727
