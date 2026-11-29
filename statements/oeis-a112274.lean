import Mathlib

/-!
# OEIS A112274: Cesàro mean of the partial sums tends to 0

Source: https://oeis.org/A112274

Credit: @max-otc

Claim: with a(n) the coefficients of k(q) = q * Product (1-q^(10k-1))(1-q^(10k-2))(1-q^(10k-8))(1-q^(10k-9)) / ((1-q^(10k-3))(1-q^(10k-4))(1-q^(10k-6))(1-q^(10k-7))), the cumulative sum (a(1)+...+a(n))/n tends to 0 as n tends to infinity (Vos Post's conjecture).
Conventions: offset 1; the infinite product is truncated at k = n, which does not change the coefficient of q^n; 1/(1-q^m) is the series with coefficient 1 at multiples of m.
Not stated here: the listed cumulative sum values (data, not a conjecture).
-/

namespace OMA.S_oeis_a112274

open PowerSeries

/-- The series 1/(1 - X^m) in ℤ[[X]]. -/
noncomputable def geo (m : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk (fun j => if m ∣ j then 1 else 0)

/-- The k-th factor of the product in the g.f. -/
noncomputable def factor (k : ℕ) : PowerSeries ℤ :=
  (1 - X ^ (10 * k - 1)) * (1 - X ^ (10 * k - 2)) * (1 - X ^ (10 * k - 8)) * (1 - X ^ (10 * k - 9))
  * (geo (10 * k - 3) * geo (10 * k - 4) * geo (10 * k - 6) * geo (10 * k - 7))

/-- A112274(n): coefficient of q^n in the g.f., product truncated at k = n. -/
noncomputable def a (n : ℕ) : ℤ :=
  PowerSeries.coeff (R := ℤ) n (X * ∏ k ∈ Finset.Icc 1 n, factor k)

/-- The mean of the cumulative sums tends to 0. -/
theorem main : Filter.Tendsto
    (fun n : ℕ => ((∑ i ∈ Finset.Icc 1 n, a i : ℤ) : ℝ) / (n : ℝ))
    Filter.atTop (nhds 0) := by
  sorry

end OMA.S_oeis_a112274
