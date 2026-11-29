import OMAReductions.R_Erdos388_erdos_388_R1

/-!
# Erdős 388, uniform length bound (R1.H2): the lower block is always the longer one

For disjoint blocks `m₁ + k₁ ≤ m₂`, every factor `m₂ + j` of the upper product exceeds every factor
`m₁ + i` of the lower one. If `k₁ ≤ k₂`, the first `k₁` upper factors beat the lower product factor
by factor and the remaining ones are `≥ 1`, so the products differ. Hence every solution has
`k₂ < k₁`, and a bound on the lower length `k₁` bounds both lengths.

* `H1` (proved): every solution has `k₂ < k₁`.
* `H2` (open): the lower length `k₁` of a solution is uniformly bounded.
-/

-- Credit: @dogaozden

namespace OMA.R_Erdos388_erdos_388_R1_H2_R1

/-- In every solution the lower block is strictly longer than the upper one. -/
def H1 : Prop :=
  ∀ m₁ k₁ m₂ k₂ : ℕ, 3 < k₁ → 3 < k₂ → m₁ + k₁ ≤ m₂ →
    ∏ i ∈ Finset.Icc 1 k₁, (m₁ + i) = ∏ j ∈ Finset.Icc 1 k₂, (m₂ + j) → k₂ < k₁

/-- The open part: a uniform bound on the length of the lower block. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ m₁ k₁ m₂ k₂ : ℕ, 3 < k₁ → 3 < k₂ → m₁ + k₁ ≤ m₂ →
    ∏ i ∈ Finset.Icc 1 k₁, (m₁ + i) = ∏ j ∈ Finset.Icc 1 k₂, (m₂ + j) → k₁ ≤ K

theorem main : H1 → H2 → OMA.R_Erdos388_erdos_388_R1.H2 := by
  intro h1 h2
  obtain ⟨K, hK⟩ := h2
  unfold OMA.R_Erdos388_erdos_388_R1.H2
  refine ⟨K, fun m₁ k₁ m₂ k₂ hk₁ hk₂ hm he => ?_⟩
  have a := h1 m₁ k₁ m₂ k₂ hk₁ hk₂ hm he
  have b := hK m₁ k₁ m₂ k₂ hk₁ hk₂ hm he
  omega

end OMA.R_Erdos388_erdos_388_R1_H2_R1
