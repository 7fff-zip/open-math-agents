import Mathlib

/-!
# An irrational number with only two recurring digits in every base

Source: https://mathoverflow.net/questions/484996
Credit: @jarrettbranch

The question: *Is there any irrational number which in every base, has only 2 digits appear
infinitely often?* (Variants restricting to non-Liouville numbers, or to bases 3 and 4, are not
formalized.)

Conventions:
* The `n`-th digit after the point of `x` in base `b` is `⌊x · b^n⌋ mod b`. A digit `d < b` appears
  infinitely often when infinitely many `n` have digit `d`.
* For irrational `x` at least two digits appear infinitely often in every base, so "only 2 digits"
  is stated as "at most 2".
* `main` states that such a number exists. A disproof shows that every irrational number has at
  least three recurring digits in some base.
-/

namespace OMA.S_mo_484996

/-- The `n`-th base-`b` digit of `x` after the point. -/
noncomputable def digit (x : ℝ) (b n : ℕ) : ℤ := ⌊x * (b : ℝ) ^ n⌋ % b

/-- The question of mo-484996, stated as existence. -/
theorem main : ∃ x : ℝ, Irrational x ∧ ∀ b : ℕ, 2 ≤ b →
    {d : ℤ | {n : ℕ | digit x b n = d}.Infinite}.ncard ≤ 2 := by
  sorry

end OMA.S_mo_484996
