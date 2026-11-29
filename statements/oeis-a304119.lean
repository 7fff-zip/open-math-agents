import Mathlib

/-!
# A304119: bounds on n*3^t(n)/2^h(n) in the 3x+1 problem

Source: https://oeis.org/A304119
Credit: @max-otc

Claim: for every n ≥ 1, c ≤ n*3^A006667(n)/2^A006666(n) ≤ 1, where c = 1840049047529878113/2305843009213693952.
Conventions: n starts at 1. A006666 is the number of halving steps and A006667 the number of tripling steps to reach 1.
Both are -1 if 1 is never reached, so the ratio uses integer powers in ℚ.
Not stated here: the remarks about n = 993*2^k and about powers of 2.
-/

namespace OMA.S_oeis_a304119

/-- One 3x+1 step: halve if even, otherwise 3m+1. -/
def step (m : ℕ) : ℕ := if m % 2 = 0 then m / 2 else 3 * m + 1

/-- Number of steps to reach 1 from n (0 if never reached). -/
noncomputable def steps (n : ℕ) : ℕ := sInf {k | step^[k] n = 1}

open Classical in
/-- A006666: halving steps to reach 1, or -1 if 1 is never reached. -/
noncomputable def halv (n : ℕ) : ℤ :=
  if ∃ k, step^[k] n = 1 then
    (((Finset.range (steps n)).filter (fun i => step^[i] n % 2 = 0)).card : ℤ)
  else -1

open Classical in
/-- A006667: tripling steps to reach 1, or -1 if 1 is never reached. -/
noncomputable def trip (n : ℕ) : ℤ :=
  if ∃ k, step^[k] n = 1 then
    (((Finset.range (steps n)).filter (fun i => step^[i] n % 2 = 1)).card : ℤ)
  else -1

/-- The ratio n*3^A006667(n)/2^A006666(n). -/
noncomputable def ratio (n : ℕ) : ℚ := (n : ℚ) * (3 : ℚ) ^ (trip n) / (2 : ℚ) ^ (halv n)

theorem main : ∀ n : ℕ, 1 ≤ n →
    (1840049047529878113 / 2305843009213693952 : ℚ) ≤ ratio n ∧ ratio n ≤ 1 := by
  sorry

end OMA.S_oeis_a304119
