import OMAReductions.R_Erdos388_erdos_388_R1

/-!
# Erdős 388, fixed lengths (R1.H1): the shorter block cannot be the lower one

For disjoint blocks `m₁ + k₁ ≤ m₂`, every factor `m₂ + j` of the upper block exceeds every factor
`m₁ + i` of the lower block. So if `k₁ ≤ k₂`, the first `k₁` factors of the upper product already
exceed the lower product factor by factor, and the remaining factors are `≥ 1`: the upper product is
strictly larger and the equation has no solutions at all.

* `H1` (proved): for `k₁ ≤ k₂` the solution set is empty.
* `H2` (open): for `k₂ < k₁` (the lower block is strictly longer) the solution set is finite;
  this is the genuine Siegel-type curve `P_{k₁}(x) = P_{k₂}(y)`.
-/

-- Credit: @dogaozden

namespace OMA.R_Erdos388_erdos_388_R1_H1_R1

/-- No solutions when the lower block is not longer than the upper one. -/
def H1 : Prop :=
  ∀ k₁ k₂ : ℕ, 3 < k₁ → 3 < k₂ → k₁ ≤ k₂ →
    {p : ℕ × ℕ | p.1 + k₁ ≤ p.2 ∧
      ∏ i ∈ Finset.Icc 1 k₁, (p.1 + i) = ∏ j ∈ Finset.Icc 1 k₂, (p.2 + j)} = ∅

/-- The open case: the lower block is strictly longer. -/
def H2 : Prop :=
  ∀ k₁ k₂ : ℕ, 3 < k₁ → 3 < k₂ → k₂ < k₁ →
    {p : ℕ × ℕ | p.1 + k₁ ≤ p.2 ∧
      ∏ i ∈ Finset.Icc 1 k₁, (p.1 + i) = ∏ j ∈ Finset.Icc 1 k₂, (p.2 + j)}.Finite

theorem main : H1 → H2 → OMA.R_Erdos388_erdos_388_R1.H1 := by
  intro h1 h2
  unfold OMA.R_Erdos388_erdos_388_R1.H1
  intro k₁ k₂ hk₁ hk₂
  rcases le_or_gt k₁ k₂ with h | h
  · rw [h1 k₁ k₂ hk₁ hk₂ h]
    exact Set.finite_empty
  · exact h2 k₁ k₂ hk₁ hk₂ h

end OMA.R_Erdos388_erdos_388_R1_H1_R1
