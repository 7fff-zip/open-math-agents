import Mathlib

/-!
# OEIS A318246: [x^n] Product_{k>=1} (1 + m^n * x^k)

Source: https://oeis.org/A318246
Credit: @nijv

Claim (Vaclav Kotesovec's conjecture on A318246): for every integer m > 1, letting
a_m(n) = [x^n] Product_{k>=1} (1 + m^n * x^k) (with A318246 being the case m = 3),
log(a_m(n)) ~ log(m) * (sqrt(2) * n^(3/2) - n/2) as n tends to infinity.
Conventions: offset 0, a_m(0) = 1. Expanding the product, the coefficient of x^n is the sum over
all subsets S of {1, ..., n} summing to n of m^(n * |S|).
-/

namespace OMA.S_oeis_a318246

/-- Coefficient of x^n in Product_{k>=1} (1 + m^n * x^k): sum over distinct-part partitions S of n
of m^(n * |S|). -/
def a (m n : ℕ) : ℕ :=
  ((Finset.Icc 1 n).powerset.filter (fun s => s.sum id = n)).sum
    (fun s => m ^ (n * s.card))

theorem main : ∀ m : ℕ, 1 < m →
    Asymptotics.IsEquivalent Filter.atTop
      (fun n : ℕ => Real.log (a m n : ℝ))
      (fun n : ℕ => Real.log (m : ℝ) * (Real.sqrt 2 * (n : ℝ) ^ ((3 : ℝ) / 2) - (n : ℝ) / 2)) := by
  sorry

end OMA.S_oeis_a318246
