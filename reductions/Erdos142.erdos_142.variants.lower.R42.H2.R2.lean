import OMAReductions.R_Erdos142_erdos_142_variants_lower_R42

namespace OMA.R_Erdos142_erdos_142_variants_lower_R42_H2_R2

open Filter Erdos142
open OMA.R_Erdos142_erdos_142_variants_lower_R42
open scoped Topology

/-- The reciprocal-sum progression theorem, restricted to the lengths needed here. -/
def H1 : Prop :=
  ∀ (A : Set ℕ) (k : ℕ), 4 ≤ k → k % 2 = 0 →
    ¬ Summable (A.indicator (fun n : ℕ => (n : ℝ)⁻¹)) →
    ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ A

/-- A decreasing nonnegative summable sequence decays faster than the harmonic sequence. -/
def H2 : Prop :=
  ∀ u : ℕ → ℝ, Antitone u → (∀ j, 0 ≤ u j) → Summable u →
    Tendsto (fun j : ℕ => (j : ℝ) * u j) atTop (𝓝 0)

lemma shifted_union_free {k : ℕ} (hk : 3 ≤ k) (B : ℕ → Finset ℕ)
    (hB : ∀ j, B j ⊆ Finset.Icc 1 (4 ^ j))
    (hf : ∀ j, (B j : Set ℕ).IsAPOfLengthFree k) :
    {x : ℕ | ∃ j : ℕ, x ∈ (B j).map (addLeftEmbedding (4 * 4 ^ j))}.IsAPOfLengthFree k := by
  classical
  rw [apFree_iff (by omega : 1 < k)]
  rintro ⟨a, d, hd, h⟩
  choose! J hJ using h
  let I := (Finset.range k).image J
  apply (apFree_iff (by omega : 1 < k)).mp (shifted_blocks_free hk I B hB hf)
  refine ⟨a, d, hd, fun i hi => ?_⟩
  exact Finset.mem_biUnion.mpr ⟨J i, Finset.mem_image_of_mem J (Finset.mem_range.mpr hi), hJ i hi⟩

lemma summable_block_density (hrec : H1) (k : ℕ) (hk : 4 ≤ k) (he : k % 2 = 0) :
    Summable (fun j : ℕ => (r k (4 ^ j) : ℝ) / (4 : ℝ) ^ j) := by
  classical
  choose B hB hf hcard using fun j : ℕ => exists_maximizer (k := k) (by omega) (4 ^ j)
  let P := fun j : ℕ => (B j).map (addLeftEmbedding (4 * 4 ^ j))
  let A : Set ℕ := {x | ∃ j, x ∈ P j}
  let w := A.indicator (fun n : ℕ => (n : ℝ)⁻¹)
  have hA : A.IsAPOfLengthFree k := shifted_union_free (by omega) B hB hf
  have hw : Summable w := by
    by_contra hn
    exact (apFree_iff (by omega : 1 < k)).mp hA (hrec A k hk he hn)
  have hw0 (x : ℕ) : 0 ≤ w x := Set.indicator_nonneg (fun _ _ => by positivity) x
  apply summable_of_sum_le (c := 5 * ∑' x, w x) (fun j => by positivity)
  intro I
  have hmass (j : ℕ) : (r k (4 ^ j) : ℝ) / (4 : ℝ) ^ j ≤ 5 * ∑ x ∈ P j, w x := by
    have heq : ∑ x ∈ P j, w x = ∑ x ∈ P j, (x : ℝ)⁻¹ := by
      apply Finset.sum_congr rfl
      intro x hx
      exact Set.indicator_of_mem (show x ∈ A from ⟨j, hx⟩) _
    rw [heq, hcard j]
    have hm := shiftBlock_reciprocal_lower (hB j)
    change ((B j).card : ℝ) / (5 * 4 ^ j) ≤ ∑ x ∈ P j, (x : ℝ)⁻¹ at hm
    calc
      _ = 5 * ((B j).card / (5 * (4 : ℝ) ^ j)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hm (by norm_num)
  calc
    _ ≤ ∑ j ∈ I, 5 * ∑ x ∈ P j, w x := Finset.sum_le_sum fun j _ => hmass j
    _ = 5 * ∑ x ∈ I.biUnion P, w x := by
      rw [← Finset.mul_sum, Finset.sum_biUnion (shiftBlocks_pairwiseDisjoint I B hB)]
    _ ≤ _ := mul_le_mul_of_nonneg_left (hw.sum_le_tsum _ (fun x _ => hw0 x)) (by norm_num)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R42.H2 := by
  intro hrec hdecay k hk he
  have h := hdecay _ (blockDensity_antitone (k := k) (by omega)) (fun j => by positivity)
    (summable_block_density hrec k hk he)
  apply littleO_of_blockDensity (by omega)
  intro δ hδ
  exact (h.eventually (gt_mem_nhds hδ)).mono fun _ hx => le_of_lt hx

end OMA.R_Erdos142_erdos_142_variants_lower_R42_H2_R2
