import OMAReductions.R_Erdos142_erdos_142_variants_lower_R42

namespace OMA.R_Erdos142_erdos_142_variants_lower_R42_H2_R3

open Erdos142 Filter
open OMA.R_Erdos142_erdos_142_variants_lower_R42
open scoped BigOperators

/-- Uniform reciprocal mass bound for finite progression-free sets. -/
def H1 : Prop :=
  ∀ k : ℕ, 4 ≤ k → k % 2 = 0 → ∃ C : ℝ, ∀ S : Finset ℕ,
    (S : Set ℕ).IsAPOfLengthFree k → (∑ x ∈ S, (x : ℝ)⁻¹) ≤ C

/-- The monotone summability lemma in bounded partial sum form. -/
def H2 : Prop :=
  ∀ u : ℕ → ℝ, (∀ j, 0 ≤ u j) → Antitone u →
    (∃ C : ℝ, ∀ n : ℕ, (∑ j ∈ Finset.range n, u j) ≤ C) →
    ∀ δ : ℝ, 0 < δ → ∀ᶠ j : ℕ in atTop, (j : ℝ) * u j ≤ δ

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R42.H2 := by
  intro hmass hdecay k hk heven
  obtain ⟨C, hC⟩ := hmass k hk heven
  have hk' : 1 < k := by omega
  apply littleO_of_blockDensity hk'
  apply hdecay _ (fun j => by positivity) (blockDensity_antitone hk')
  refine ⟨5 * C, fun n => ?_⟩
  choose B hB hf hcard using fun j : ℕ => exists_maximizer hk' (4 ^ j)
  let I := Finset.range n
  let S := I.biUnion (fun j => (B j).map (addLeftEmbedding (4 * 4 ^ j)))
  have hfree : (S : Set ℕ).IsAPOfLengthFree k := shifted_blocks_free (by omega) I B hB hf
  have hbound : (∑ j ∈ I, (r k (4 ^ j) : ℝ) / (4 : ℝ) ^ j / 5) ≤ C := calc
    _ ≤ ∑ j ∈ I, ∑ x ∈ (B j).map (addLeftEmbedding (4 * 4 ^ j)), (x : ℝ)⁻¹ := by
      apply Finset.sum_le_sum
      intro j _
      simpa only [hcard, div_div, mul_comm (5 : ℝ)] using
        shiftBlock_reciprocal_lower (hB j)
    _ = ∑ x ∈ S, (x : ℝ)⁻¹ := (Finset.sum_biUnion (shiftBlocks_pairwiseDisjoint I B hB)).symm
    _ ≤ C := hC S hfree
  rw [← Finset.sum_div] at hbound
  simpa only [mul_comm C] using (div_le_iff₀ (by norm_num : (0 : ℝ) < 5)).mp hbound

end OMA.R_Erdos142_erdos_142_variants_lower_R42_H2_R3
