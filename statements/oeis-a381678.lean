import Mathlib

/-!
# OEIS A381678: 11^k with exactly n ones

Source: https://oeis.org/A381678
Credit: @max-otc

Claim: a(n) = -1 for n = 18622, 62206, 74453, 133125. That is, no power 11^k has exactly n ones in its decimal expansion for these n.
Conventions: a(n) is the least k such that 11^k has exactly n digits equal to 1 in base 10, or -1 if there is no such k. Offset is 1.
Not stated here: the 'etc.' (further unnamed n with a(n) = -1) is left out. The remark that a(0) = -1 is provable is also left out, since it lies outside the offset.
-/

namespace OMA.S_oeis_a381678

open Classical in
/-- `a n` is the least `k` such that `11^k` has exactly `n` decimal digits equal to 1, or `-1` if no such `k` exists. -/
noncomputable def a (n : ℕ) : ℤ :=
  if h : ∃ k : ℕ, ((Nat.digits 10 (11 ^ k)).count 1 = n) then (Nat.find h : ℤ) else -1

theorem main : a 18622 = -1 ∧ a 62206 = -1 ∧ a 74453 = -1 ∧ a 133125 = -1 := by
  sorry

end OMA.S_oeis_a381678
