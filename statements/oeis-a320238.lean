import Mathlib

/-!
# OEIS A320238: G.f. Product_{k>=1, j>=1} (1 + x^(k*j)) / (1 - x^(k*j))^2

Source: https://oeis.org/A320238
Credit: @nijv

Claim (Vaclav Kotesovec's conjecture): log(a(n)) ~ Pi * sqrt(5 * n * log(n) / 6) as n tends to infinity.
Conventions: offset 0. Grouping factors by m = k * j gives multiplicity d(m) = (Nat.divisors m).card.
Only m ≤ n affects the coefficient of x^n, so the product is truncated to m in 1..n over PowerSeries ℕ.
-/

namespace OMA.S_oeis_a320238

open PowerSeries

/-- The power series 1 / (1 - x^m) = Sum_{j>=0} x^(m*j) over ℕ. -/
noncomputable def geom (m : ℕ) : PowerSeries ℕ :=
  PowerSeries.mk fun i => if m ∣ i then 1 else 0

/-- A320238(n): coefficient of x^n in Product_{m=1..n} ((1 + x^m) / (1 - x^m)^2)^d(m). -/
noncomputable def a (n : ℕ) : ℕ :=
  PowerSeries.coeff n
    (∏ m ∈ Finset.Icc 1 n,
      (((1 + (PowerSeries.X : PowerSeries ℕ) ^ m) * (geom m) ^ 2) ^ (Nat.divisors m).card))

theorem main :
    Asymptotics.IsEquivalent Filter.atTop
      (fun n : ℕ => Real.log (a n : ℝ))
      (fun n : ℕ => Real.pi * Real.sqrt (5 * (n : ℝ) * Real.log (n : ℝ) / 6)) := by
  sorry

end OMA.S_oeis_a320238
