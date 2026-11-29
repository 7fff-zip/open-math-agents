import Mathlib

/-!
Source: https://mathoverflow.net/questions/303934

The unqualified logarithm is read as the natural logarithm. The second
claim gives a boundedness result for any logarithm base greater than 3/2.
-/

open Polynomial Filter Finset
open scoped Topology

namespace OMA.S_mo_303934

/-- The proposed constraints before the logarithmic degree bound. -/
def GrowthData (p : ℕ[X]) (m n : ℕ) : Prop :=
  0 < n ∧ p.natDegree = m ∧ p.eval 1 = n ∧ p.eval 2 ≤ n * m ∧ p.eval 3 = n ^ 2

theorem main :
    (¬ ∃ (p : ℕ[X]) (m n : ℕ), GrowthData p m n ∧ (m : ℝ) ≤ Real.log n) ∧
    (∀ b : ℝ, 3 / 2 < b → ∃ N : ℕ, ∀ (p : ℕ[X]) (m n : ℕ),
      GrowthData p m n → b ^ m ≤ (n : ℝ) → n ≤ N) := by sorry

end OMA.S_mo_303934
