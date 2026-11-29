import Mathlib

/-!
# A340445: Number of partitions of n into 3 parts that are not all the same

Source: https://oeis.org/A340445
Credit: R. J. Mathar (comment in A340445, Jan 14 2021)

Conjecture (comment in A340445): A340445 is conjecturally the same as A230059, apart from the
offset.

A230059 (offset 1) gives the number of irreducible zeta values of weight 2n+1 and depth three as
predicted by the Broadhurst-Kreimer conjecture; its listed terms are the coefficients of the
Broadhurst-Kreimer generating function x^5 (1 + x - x^2) / ((1 - x) (1 - x^2) (1 - x^3)) given in
A230059. Since the true counts of irreducible zeta values are not known, A230059 is formalized as
this generating function, which is what its data records.

Conventions:
* A340445 has offset 0. a(n) is the number of triples (x, y, z) of positive integers with
  x <= y <= z, x + y + z = n and not x = y = z (a partition of n into exactly 3 parts, not all
  equal). All parts lie in [1, n], so the triples are enumerated in that box.
* A230059 has offset 1, and A230059(m) is the coefficient of x^m in the generating function above
  (a power series over the rationals; the denominator has constant coefficient 1).
* Apart from the offset means: a(n) = A230059(n + 1) for every n >= 0 (both start 0, 0, 0, 0, 1).
-/

namespace OMA.S_oeis_a340445

/-- A340445: the number of partitions of `n` into 3 parts that are not all the same. -/
def a (n : ℕ) : ℕ :=
  ((Finset.Icc 1 n ×ˢ Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter (fun t : ℕ × ℕ × ℕ =>
    t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2 ∧ t.1 + t.2.1 + t.2.2 = n ∧ ¬ (t.1 = t.2.1 ∧ t.2.1 = t.2.2))).card

/-- The Broadhurst-Kreimer generating function of A230059:
`x^5 (1 + x - x^2) / ((1 - x) (1 - x^2) (1 - x^3))`. -/
noncomputable def bkGF : PowerSeries ℚ :=
  PowerSeries.X ^ 5 * (1 + PowerSeries.X - PowerSeries.X ^ 2) *
    ((1 - PowerSeries.X) * (1 - PowerSeries.X ^ 2) * (1 - PowerSeries.X ^ 3))⁻¹

/-- A230059(m), the coefficient of `x^m` in the Broadhurst-Kreimer generating function. -/
noncomputable def A230059 (m : ℕ) : ℚ := PowerSeries.coeff m bkGF

/-- Mathar's conjecture: A340445 is A230059 shifted by one, `a(n) = A230059(n + 1)`. -/
theorem main : ∀ n : ℕ, (a n : ℚ) = A230059 (n + 1) := by
  sorry

end OMA.S_oeis_a340445
