import Mathlib

/-!
# OEIS A290735: Andrews' weighted count of self-conjugate partitions of 4n+1 into odd parts

Source: https://oeis.org/A290735
Credit: Sudharsan Rajendiran

A290735(n) (offset 0) is a weighted sum over the self-conjugate partitions of `4n + 1` into odd
parts (Andrews, 2016). Its g.f. (Maple code in the entry) is
`D1(q) = Sum_{m>=0} (-1)^m q^(m(m+1)) / ((q; q^2)_(m+1) (1 - q^(2m+1)))`, where
`(q; q^2)_(m+1) = Prod_{j=0..m} (1 - q^(2j+1))`. Andrews conjectures that `a(n) > 0` for all `n`
(known for `n <= 1000`). We state this conjecture. (Andrews' second conjecture,
`a(n) > |A290737(n) + A290739(n)|` for `n >= 2`, is the conjecture of the sibling entry A290740 and is
not repeated here.)

Conventions: we work in `PowerSeries ℚ`. The `m`-th summand is `O(q^(m(m+1)))`, so the coefficient
of `q^n` in `D1` equals the coefficient of `q^n` in the finite sum over `m ∈ range (n + 1)`; we
define `a(n)` that way. Each denominator has constant coefficient `1` and is inverted with `⁻¹`.
-/

namespace OMA.S_oeis_a290735

open PowerSeries

/-- The denominator `(q; q^2)_(m+1) (1 - q^(2m+1))` of the `m`-th summand. -/
noncomputable def den (m : ℕ) : PowerSeries ℚ :=
  (∏ j ∈ Finset.range (m + 1), (1 - X ^ (2 * j + 1))) * (1 - X ^ (2 * m + 1))

/-- The `m`-th summand `(-1)^m q^(m(m+1)) / ((q; q^2)_(m+1) (1 - q^(2m+1)))` of `D1`. -/
noncomputable def term (m : ℕ) : PowerSeries ℚ :=
  (-1) ^ m * X ^ (m * (m + 1)) * (den m)⁻¹

/-- A290735(n): the coefficient of `q^n` in `D1(q)`. -/
noncomputable def a (n : ℕ) : ℚ :=
  coeff n (∑ m ∈ Finset.range (n + 1), term m)

theorem main : ∀ n : ℕ, 0 < a n := by
  sorry

end OMA.S_oeis_a290735
