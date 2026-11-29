import Mathlib

/-!
# OEIS A379446: number of ones in the binary expansion of 10^(10^n)

Source: https://oeis.org/A379446
Credit: Sudharsan Rajendiran

A379446(n) is the number of ones in the binary expansion of `10^(10^n)`. The entry conjectures that
`lim_{n->oo} a(n) / 10^n = log(5)/log(4)` (compare A153201).

Conventions: the binary weight is the number of `1` digits of `Nat.digits 2`. The offset is 0.
-/

namespace OMA.S_oeis_a379446

/-- A379446(n): the number of ones in the binary expansion of `10^(10^n)`. -/
def a (n : ℕ) : ℕ :=
  (Nat.digits 2 (10 ^ (10 ^ n))).count 1

theorem main :
    Filter.Tendsto (fun n : ℕ => (a n : ℝ) / (10 : ℝ) ^ n) Filter.atTop
      (nhds (Real.log 5 / Real.log 4)) := by
  sorry

end OMA.S_oeis_a379446
