import OMAReductions.R_Erdos142_erdos_142_variants_lower_R40

namespace OMA.R_Erdos142_erdos_142_variants_lower_R40_H2_R3

open Erdos142 Filter
open OMA.R_Erdos142_erdos_142_variants_lower_R40
  (apFree_iff exists_maximizer shifted_blocks_free shiftBlocks_pairwiseDisjoint
   shiftBlock_reciprocal_lower blockDensity_antitone littleO_of_blockDensity)

/-- The four-term reciprocal-sum theorem. -/
def H1 : Prop :=
  ∀ A : Set ℕ, A.IsAPOfLengthFree 4 →
    Summable (A.indicator (fun n : ℕ => (n : ℝ)⁻¹))

/-- A decreasing nonnegative sequence with bounded partial sums is little-o of 1/j.
Compare the last half of each partial sum with its final term. -/
def H2 : Prop :=
  ∀ u : ℕ → ℝ, Antitone u → (∀ j, 0 ≤ u j) →
    (∃ C : ℝ, ∀ n, ∑ j ∈ Finset.range n, u j ≤ C) →
    ∀ δ : ℝ, 0 < δ → ∀ᶠ j : ℕ in atTop, (j : ℝ) * u j ≤ δ

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R40.H2 := by
  classical
  intro hrec hdecay
  choose B hB hf hcard using fun j : ℕ => exists_maximizer (by decide : 1 < 4) (4 ^ j)
  let T := fun j => (B j).map (addLeftEmbedding (4 * 4 ^ j))
  let A : Set ℕ := {x | ∃ j, x ∈ T j}
  have hA : A.IsAPOfLengthFree 4 := by
    apply (apFree_iff (by decide : 1 < 4)).mpr
    rintro ⟨a, d, hd, hall⟩
    have hm (i : Fin 4) : ∃ j, a + i.val * d ∈ T j := hall i.val i.isLt
    choose idx hidx using hm
    let I := Finset.univ.image idx
    have hfinite := shifted_blocks_free (by decide : 3 ≤ 4) I B hB hf
    apply (apFree_iff (by decide : 1 < 4)).mp hfinite
    refine ⟨a, d, hd, fun i hi => Finset.mem_biUnion.mpr ?_⟩
    exact ⟨idx ⟨i, hi⟩, Finset.mem_image_of_mem idx (Finset.mem_univ _), hidx ⟨i, hi⟩⟩
  let w := A.indicator (fun x : ℕ => (x : ℝ)⁻¹)
  have hw : Summable w := hrec A hA
  apply littleO_of_blockDensity (by decide : 1 < 4)
  apply hdecay _ (blockDensity_antitone (by decide : 1 < 4)) (fun _ => by positivity)
  refine ⟨5 * ∑' x, w x, fun n => ?_⟩
  let I := Finset.range n
  let S := I.biUnion T
  have hterm (j : ℕ) :
      (r 4 (4 ^ j) : ℝ) / (4 : ℝ) ^ j ≤ 5 * ∑ x ∈ T j, w x := by
    have he (x : ℕ) (hx : x ∈ T j) : w x = (x : ℝ)⁻¹ :=
      Set.indicator_of_mem (show x ∈ A from ⟨j, hx⟩) _
    rw [Finset.sum_congr rfl he, hcard]
    have hb := shiftBlock_reciprocal_lower (hB j)
    change _ ≤ ∑ x ∈ T j, (x : ℝ)⁻¹ at hb
    rw [mul_comm (5 : ℝ), ← div_div] at hb
    linarith
  calc
    _ ≤ ∑ j ∈ I, 5 * ∑ x ∈ T j, w x := Finset.sum_le_sum fun j _ => hterm j
    _ = 5 * ∑ x ∈ S, w x := by
      rw [← Finset.mul_sum, Finset.sum_biUnion (shiftBlocks_pairwiseDisjoint I B hB)]
    _ ≤ _ := mul_le_mul_of_nonneg_left (hw.sum_le_tsum S fun x _ =>
      Set.indicator_nonneg (fun _ _ => by positivity) x) (by norm_num)

end OMA.R_Erdos142_erdos_142_variants_lower_R40_H2_R3
