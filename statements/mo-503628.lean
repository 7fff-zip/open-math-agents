import Mathlib

/-! MathOverflow question 503628: https://mathoverflow.net/questions/503628 -/

namespace OMA.S_mo_503628

open Matrix

/-- Real eigenvalues of the squared-distance matrix of a finite configuration. -/
def eigenvalues {I X : Type*} [Fintype I] [MetricSpace X] (p : I → X) : Set ℝ :=
  {a | ∃ v : I → ℝ, v ≠ 0 ∧ (fun i j => dist (p i) (p j) ^ 2 : Matrix I I ℝ) *ᵥ v = a • v}

/-- Take two equally large clusters with distance one within a cluster and
two across clusters. These distances define a metric on two disjoint copies
of the naturals, so one can keep adding a point to each cluster. For 2m
points the extremal eigenvalues are 5m-1 and -3m-1. -/
theorem main : ∀ {X : Type*} [MetricSpace X] (k : ℕ) (p : Bool × Fin (k+1) → X),
    (∀ i j, dist (p i) (p j) = if i = j then 0 else if i.1 = j.1 then 1 else 2) →
    IsGreatest (eigenvalues p) (5 * (k+1 : ℝ) - 1) ∧
    IsLeast (eigenvalues p) (-3 * (k+1 : ℝ) - 1) := by sorry

end OMA.S_mo_503628
