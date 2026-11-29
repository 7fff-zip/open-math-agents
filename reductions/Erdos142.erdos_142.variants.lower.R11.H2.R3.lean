import OMAReductions.R_Erdos142_erdos_142_variants_lower_R11

/-! Bound the sum of extremal block densities by packing translated maximizers. -/
namespace OMA.R_Erdos142_erdos_142_variants_lower_R11_H2_R3

open Filter Erdos142
open OMA.R_Erdos142_erdos_142_variants_lower_R11

/-- Uniform reciprocal mass bound for finite progression-free sets. -/
def H1 : Prop :=
  ∀ k : ℕ, 4 ≤ k → ∃ C : ℝ, ∀ S : Finset ℕ,
    (S : Set ℕ).IsAPOfLengthFree k → (∑ x ∈ S, (x : ℝ)⁻¹) ≤ C

/-- A decreasing nonnegative sequence with bounded partial sums is little-o of 1/n. -/
def H2 : Prop :=
  ∀ a : ℕ → ℝ, Antitone a → (∀ j, 0 ≤ a j) →
    (∃ C : ℝ, ∀ n : ℕ, (∑ j ∈ Finset.range n, a j) ≤ C) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ j : ℕ in atTop, (j : ℝ) * a j ≤ ε

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R11.H2 := by
  intro hmass hdecay k hk
  have hk' : 1 < k := by omega
  apply hdecay _ (blockDensity_antitone hk') (fun j => by positivity)
  obtain ⟨C, hC⟩ := hmass k hk
  choose B hB hf he using fun j : ℕ => exists_maximizer hk' (4 ^ j)
  refine ⟨5 * C, fun n => ?_⟩
  let T := fun j : ℕ => (B j).map (addLeftEmbedding (4 * 4 ^ j))
  let I := Finset.range n
  have hbound := hC (I.biUnion T) (shifted_blocks_free (by omega) I B hB hf)
  have hsplit := Finset.sum_biUnion (f := fun x : ℕ => (x : ℝ)⁻¹)
    (shiftBlocks_pairwiseDisjoint I B hB)
  calc
    _ ≤ ∑ j ∈ I, 5 * (∑ x ∈ T j, (x : ℝ)⁻¹) := by
      apply Finset.sum_le_sum
      intro j _
      have h := shiftBlock_reciprocal_lower (hB j)
      change (r k (4 ^ j) : ℝ) / 4 ^ j ≤ _
      rw [he j]
      calc
        _ = 5 * ((B j).card / (5 * (4 : ℝ) ^ j)) := by ring_nf
        _ ≤ _ := mul_le_mul_of_nonneg_left h (by norm_num)
    _ = 5 * (∑ x ∈ I.biUnion T, (x : ℝ)⁻¹) := by
      rw [← Finset.mul_sum]
      exact congrArg ((5 : ℝ) * ·) hsplit.symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hbound (by norm_num)

end OMA.R_Erdos142_erdos_142_variants_lower_R11_H2_R3
