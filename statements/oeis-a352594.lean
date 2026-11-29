import Mathlib

/-!
# OEIS A352594: expansion of sqrt(phi) in base phi, and its asymptotic density

Source: https://oeis.org/A352594

Credit: @max-otc

Claim: the Cesàro mean (1/n) * Sum_{k=1..n} a(k) tends to 1/(sqrt(5)*phi) (Eldar's conjecture, answering Kotesovec's question).
Conventions: offset 1, a(1) is the digit at phi^0, a(k) the digit at phi^(-(k-1)). The expansion is the greedy one (no two adjacent 1s), computed by the remainder recursion below.
Not stated here: nothing; the conjecture is stated in full, with phi = Real.goldenRatio.
-/

namespace OMA.S_oeis_a352594

/-- Greedy remainder: `rem 0 = sqrt phi`; at step n, subtract phi^(-n) if it fits. -/
noncomputable def rem : ℕ → ℝ
  | 0 => Real.sqrt Real.goldenRatio
  | n + 1 => if (Real.goldenRatio⁻¹) ^ n ≤ rem n then rem n - (Real.goldenRatio⁻¹) ^ n else rem n

/-- A352594 with offset 1: digit of phi^(-(n-1)) in the greedy base-phi expansion of sqrt phi. -/
noncomputable def a (n : ℕ) : ℕ :=
  if (Real.goldenRatio⁻¹) ^ (n - 1) ≤ rem (n - 1) then 1 else 0

theorem main : Filter.Tendsto
    (fun n : ℕ => (1 / (n : ℝ)) * ∑ k ∈ Finset.Icc 1 n, (a k : ℝ))
    Filter.atTop (nhds (1 / (Real.sqrt 5 * Real.goldenRatio))) := by
  sorry

end OMA.S_oeis_a352594
