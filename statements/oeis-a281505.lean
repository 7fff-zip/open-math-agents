import Mathlib

/-!
# OEIS A281505: numbers y^2 - x^2 with x^2 + y^2 prime and 0 < x < y

Source: https://oeis.org/A281505
Credit: Sudharsan Rajendiran

A281505 lists, in increasing order (offset 1), the numbers of the form `y^2 - x^2` such that
`x^2 + y^2` is prime and `0 < x < y`. Carl Pomerance conjectured (Jan 25 2017) that
`a(n) = n (log n)^c / (log log n)^O(1)`, where `c = 1 - (1 + log log 2)/log 2 = 0.086...`.

Conventions: `a n = Nat.nth P (n - 1)` where `P m` says `m` has such a representation (the set is
infinite, so `Nat.nth` enumerates it). The factor `(log log n)^O(1)` is read as `(log log n)^(e(n))`
with `e` bounded, i.e. there is a constant `E` such that eventually
`n (log n)^c / (log log n)^E ≤ a(n) ≤ n (log n)^c (log log n)^E`.
-/

namespace OMA.S_oeis_a281505

/-- `m` is of the form `y^2 - x^2` with `0 < x < y` and `x^2 + y^2` prime. -/
def P (m : ℕ) : Prop :=
  ∃ x y : ℕ, 0 < x ∧ x < y ∧ m = y ^ 2 - x ^ 2 ∧ (x ^ 2 + y ^ 2).Prime

/-- A281505(n), the `n`-th such number (offset 1). -/
noncomputable def a (n : ℕ) : ℕ := Nat.nth P (n - 1)

/-- Pomerance's exponent `c = 1 - (1 + log log 2)/log 2`. -/
noncomputable def c : ℝ := 1 - (1 + Real.log (Real.log 2)) / Real.log 2

theorem main :
    ∃ E : ℝ, ∀ᶠ n : ℕ in Filter.atTop,
      (n : ℝ) * Real.log n ^ c / Real.log (Real.log n) ^ E ≤ (a n : ℝ) ∧
        (a n : ℝ) ≤ (n : ℝ) * Real.log n ^ c * Real.log (Real.log n) ^ E := by
  sorry

end OMA.S_oeis_a281505
