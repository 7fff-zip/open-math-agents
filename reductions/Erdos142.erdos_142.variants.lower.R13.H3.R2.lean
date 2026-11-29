import OMAReductions.R_Erdos142_erdos_142_variants_lower_R13

/-!
Translate one extremal progression-free set from each scale into a separate block.
Their union is progression-free, and its reciprocal sum bounds the sum of all
block densities up to a factor of five.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R13_H3_R2

open Erdos142 Filter OMA.R_Erdos142_erdos_142_variants_lower_R13
open scoped Topology

/-- The reciprocal-sum progression theorem, in contrapositive form. -/
def H1 : Prop :=
  ∀ (k : ℕ), 4 ≤ k → 2 ≤ k % 5 → ∀ A : Set ℕ,
    (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ A) →
    Summable (A.indicator (fun x : ℕ => (x : ℝ)⁻¹))

/-- The terms of a decreasing nonnegative convergent series are little-o of 1/n. -/
def H2 : Prop :=
  ∀ f : ℕ → ℝ, (∀ n, 0 ≤ f n) → Antitone f → Summable f →
    Tendsto (fun n : ℕ => (n : ℝ) * f n) atTop (𝓝 0)

lemma shifted_union_free {k : ℕ} (hk : 3 ≤ k) (B : ℕ → Finset ℕ)
    (hB : ∀ j, B j ⊆ Finset.Icc 1 (4 ^ j))
    (hf : ∀ j, (B j : Set ℕ).IsAPOfLengthFree k) :
    ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k,
      ∃ j : ℕ, a + i * d ∈ (B j).map (addLeftEmbedding (4 * 4 ^ j)) := by
  classical
  rintro ⟨a, d, hd, h⟩
  choose! J hJ using h
  let I := (Finset.range k).image J
  apply (apFree_iff (by omega : 1 < k)).mp (shifted_blocks_free hk I B hB hf)
  refine ⟨a, d, hd, fun i hi => ?_⟩
  exact Finset.mem_biUnion.mpr ⟨J i, Finset.mem_image_of_mem J (Finset.mem_range.mpr hi),
    hJ i hi⟩

lemma block_densities_summable (h : H1) {k : ℕ} (hk : 4 ≤ k) (hm : 2 ≤ k % 5) :
    Summable (fun j : ℕ => (r k (4 ^ j) : ℝ) / (4 : ℝ) ^ j) := by
  classical
  choose B hB hf hcard using fun j : ℕ => exists_maximizer (by omega : 1 < k) (4 ^ j)
  let T := fun j : ℕ => (B j).map (addLeftEmbedding (4 * 4 ^ j))
  let A : Set ℕ := {x | ∃ j, x ∈ T j}
  let w := A.indicator (fun x : ℕ => (x : ℝ)⁻¹)
  have hs : Summable w := h k hk hm A (shifted_union_free (by omega) B hB hf)
  have hw (x : ℕ) : 0 ≤ w x := by
    by_cases hx : x ∈ A <;> simp [w, hx]
  apply summable_of_sum_le (c := 5 * ∑' x, w x) (fun j => by positivity)
  intro I
  have hmass (j : ℕ) : (r k (4 ^ j) : ℝ) / (4 : ℝ) ^ j ≤ 5 * ∑ x ∈ T j, w x := by
    have he : ∑ x ∈ T j, w x = ∑ x ∈ T j, (x : ℝ)⁻¹ := by
      apply Finset.sum_congr rfl
      intro x hx
      exact Set.indicator_of_mem (show x ∈ A from ⟨j, hx⟩) _
    rw [he, hcard j]
    have hb := shiftBlock_reciprocal_lower (hB j)
    change _ ≤ ∑ x ∈ T j, (x : ℝ)⁻¹ at hb
    calc
      _ = 5 * ((B j).card / (5 * (4 : ℝ) ^ j)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hb (by norm_num)
  calc
    _ ≤ ∑ j ∈ I, 5 * ∑ x ∈ T j, w x := Finset.sum_le_sum fun j _ => hmass j
    _ = 5 * ∑ x ∈ I.biUnion T, w x := by
      rw [← Finset.mul_sum, Finset.sum_biUnion (shiftBlocks_pairwiseDisjoint I B hB)]
    _ ≤ _ := mul_le_mul_of_nonneg_left (hs.sum_le_tsum _ (fun x _ => hw x)) (by norm_num)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R13.H3 := by
  intro hsum hdecay k hk hm δ hδ
  have hl := hdecay _ (fun j => by positivity) (blockDensity_antitone (by omega : 1 < k))
    (block_densities_summable hsum hk hm)
  exact (hl.eventually_lt_const hδ).mono fun _ h => h.le

end OMA.R_Erdos142_erdos_142_variants_lower_R13_H3_R2
