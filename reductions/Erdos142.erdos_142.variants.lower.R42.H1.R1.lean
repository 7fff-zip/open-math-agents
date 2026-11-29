import OMAReductions.R_Erdos142_erdos_142_variants_lower_R42

/-! Packing extremal sets in disjoint translated intervals bounds the partial sums of
their densities at powers of four by five times a uniform reciprocal-sum bound. -/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R42_H1_R1

open Erdos142 Filter OMA.R_Erdos142_erdos_142_variants_lower_R42
open scoped Topology

/-- A uniform reciprocal-sum bound for finite sets avoiding an odd progression length. -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → k % 2 = 1 → ∃ C : ℝ, ∀ S : Finset ℕ,
    (S : Set ℕ).IsAPOfLengthFree k → (∑ x ∈ S, (x : ℝ)⁻¹) ≤ C

/-- Olivier's theorem in its bounded partial sums form. -/
def H2 : Prop :=
  ∀ a : ℕ → ℝ, (∀ n, 0 ≤ a n) → Antitone a →
    (∃ M : ℝ, ∀ n, ∑ j ∈ Finset.range n, a j ≤ M) →
    Tendsto (fun n : ℕ => (n : ℝ) * a n) atTop (𝓝 0)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R42.H1 := by
  intro hmass hdecay k hk hodd
  have hk' : 1 < k := by omega
  let a (j : ℕ) := (r k (4 ^ j) : ℝ) / (4 : ℝ) ^ j
  obtain ⟨C, hC⟩ := hmass k hk hodd
  choose B hB hf hcard using fun j : ℕ => exists_maximizer hk' (4 ^ j)
  have hbound (n : ℕ) : ∑ j ∈ Finset.range n, a j ≤ 5 * C := by
    let I := Finset.range n
    let block (j : ℕ) := (B j).map (addLeftEmbedding (4 * 4 ^ j))
    have hlocal (j : ℕ) : a j ≤ 5 * ∑ x ∈ block j, (x : ℝ)⁻¹ := by
      have h := shiftBlock_reciprocal_lower (hB j)
      change (B j).card / (5 * (4 : ℝ) ^ j) ≤ ∑ x ∈ block j, (x : ℝ)⁻¹ at h
      rw [mul_comm (5 : ℝ), ← div_div] at h
      dsimp only [a]
      rw [hcard j]
      linarith
    calc
      _ ≤ ∑ j ∈ I, 5 * ∑ x ∈ block j, (x : ℝ)⁻¹ :=
        Finset.sum_le_sum fun j _ => hlocal j
      _ = 5 * ∑ x ∈ I.biUnion block, (x : ℝ)⁻¹ := by
        rw [Finset.sum_biUnion (shiftBlocks_pairwiseDisjoint I B hB), Finset.mul_sum]
      _ ≤ 5 * C := by
        exact mul_le_mul_of_nonneg_left (hC _ (shifted_blocks_free hk I B hB hf)) (by norm_num)
  have hlim := hdecay a (fun j => by dsimp [a]; positivity)
    (blockDensity_antitone hk') ⟨5 * C, hbound⟩
  apply littleO_of_blockDensity hk'
  intro δ hδ
  exact ((tendsto_order.mp hlim).2 δ hδ).mono fun _ h => h.le

end OMA.R_Erdos142_erdos_142_variants_lower_R42_H1_R1
