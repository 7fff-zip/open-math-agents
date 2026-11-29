import OMAReductions.R_Erdos142_erdos_142_variants_lower_R42

-- Reduction Erdos142.erdos_142.variants.lower.R42.H1.R3 of step Erdos142.erdos_142.variants.lower.R42.H1
-- Credit: @bennybuoy

namespace OMA.R_Erdos142_erdos_142_variants_lower_R42_H1_R3

open Asymptotics Erdos142 Filter
open scoped Topology

/-- The reciprocal-sum theorem in its bounded finite subsums formulation.
The bound may depend on the entire progression-free set. -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → k % 2 = 1 → ∀ A : Set ℕ, A.IsAPOfLengthFree k →
    ∃ C : ℝ, ∀ S : Finset ℕ, (S : Set ℕ) ⊆ A → ∑ x ∈ S, (x : ℝ)⁻¹ ≤ C

/-- One progression-free set can simultaneously realize the extremal cardinality
on every base-four scale in the separated intervals (4 · 4^j, 5 · 4^j]. -/
def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k → k % 2 = 1 →
    ∃ A : Set ℕ, A.IsAPOfLengthFree k ∧ ∃ B : ℕ → Finset ℕ,
      ∀ j, (B j : Set ℕ) ⊆ A ∧ B j ⊆ Finset.Ioc (4 * 4 ^ j) (5 * 4 ^ j) ∧
        (B j).card = r k (4 ^ j)

open OMA.R_Erdos142_erdos_142_variants_lower_R42

/-- A summable decreasing density has decay strictly faster than reciprocal scale. -/
lemma tendsto_nat_mul_of_antitone_summable {d : ℕ → ℝ}
    (hanti : Antitone d) (hpos : ∀ n, 0 ≤ d n) (hsum : Summable d) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * d n) atTop (𝓝 0) := by
  have hhalf : Tendsto (fun n : ℕ ↦ n / 2) atTop atTop := by
    refine tendsto_atTop_atTop.mpr fun m ↦ ⟨2 * m, fun n hn ↦ ?_⟩
    omega
  have hblock : Tendsto (fun n : ℕ ↦ ∑ i ∈ Finset.Ico (n / 2) n, d i) atTop (𝓝 0) := by
    have h := hsum.tendsto_sum_tsum_nat
    simpa [Function.comp_def, Finset.sum_Ico_eq_sub d (Nat.div_le_self _ _)]
      using h.sub (h.comp hhalf)
  apply squeeze_zero (fun n ↦ mul_nonneg (Nat.cast_nonneg _) (hpos _))
    (fun n ↦ ?_) (by simpa using hblock.const_mul 2)
  have hcard : (n : ℝ) ≤ 2 * ((n - n / 2 : ℕ) : ℝ) := by
    exact_mod_cast (show n ≤ 2 * (n - n / 2) by omega)
  calc
    (n : ℝ) * d n ≤ (2 * ((n - n / 2 : ℕ) : ℝ)) * d n :=
      mul_le_mul_of_nonneg_right hcard (hpos _)
    _ = 2 * (∑ _i ∈ Finset.Ico (n / 2) n, d n) := by simp [Nat.card_Ico, mul_assoc]
    _ ≤ 2 * (∑ i ∈ Finset.Ico (n / 2) n, d i) := by
      gcongr with i hi
      exact hanti (Finset.mem_Ico.mp hi).2.le

lemma summable_density_to_littleO {k : ℕ} (hk : 1 < k)
    (hsum : Summable (fun j : ℕ ↦ (r k (4 ^ j) : ℝ) / (4 : ℝ) ^ j)) :
    (fun N => (r k N : ℝ)) =o[atTop] (fun N : ℕ => N / (N : ℝ).log) := by
  apply littleO_of_blockDensity hk
  have htend : Tendsto (fun j : ℕ ↦ (j : ℝ) * ((r k (4 ^ j) : ℝ) / (4 : ℝ) ^ j))
      atTop (𝓝 0) :=
    tendsto_nat_mul_of_antitone_summable (blockDensity_antitone hk) (fun _ ↦ by positivity) hsum
  intro δ hδ
  filter_upwards [((tendsto_order.1 htend).2 δ hδ)] with j hj
  exact hj.le

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R42.H1 := by
  intro hrec hpack k hk hodd
  obtain ⟨A, hA, B, hB⟩ := hpack k hk hodd
  obtain ⟨C, hC⟩ := hrec k hk hodd A hA
  apply summable_density_to_littleO (by omega)
  apply summable_of_sum_range_le (c := 5 * C) (fun _ => by positivity)
  intro n
  let I := Finset.range n
  have hd : Set.PairwiseDisjoint (I : Set ℕ) B := by
    intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro x hi hj
    have hx := Finset.mem_Ioc.mp ((hB i).2.1 hi)
    have hy := Finset.mem_Ioc.mp ((hB j).2.1 hj)
    exact hij (le_antisymm (blockIndex_le le_rfl hx.1 hy.2)
      (blockIndex_le le_rfl hy.1 hx.2))
  have hsub : ((I.biUnion B : Finset ℕ) : Set ℕ) ⊆ A := by
    intro x hx
    obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hx
    exact (hB j).1 hj
  have hblock (j : ℕ) :
      (r k (4 ^ j) : ℝ) / (4 : ℝ) ^ j ≤ 5 * ∑ x ∈ B j, (x : ℝ)⁻¹ := by
    have h := Finset.sum_le_sum (s := B j) (f := fun _ => (5 * (4 : ℝ) ^ j)⁻¹)
      (g := fun x : ℕ => (x : ℝ)⁻¹) (fun x hx => by
        obtain ⟨hl, hu⟩ := Finset.mem_Ioc.mp ((hB j).2.1 hx)
        apply inv_anti₀ (by exact_mod_cast (show 0 < x by omega))
        exact_mod_cast hu)
    simp only [Finset.sum_const, nsmul_eq_mul, (hB j).2.2, mul_inv_rev] at h
    rw [div_eq_mul_inv]
    linarith only [h]
  calc
    _ ≤ ∑ j ∈ I, 5 * ∑ x ∈ B j, (x : ℝ)⁻¹ := Finset.sum_le_sum fun j _ => hblock j
    _ = 5 * ∑ x ∈ I.biUnion B, (x : ℝ)⁻¹ := by rw [← Finset.mul_sum, Finset.sum_biUnion hd]
    _ ≤ 5 * C := mul_le_mul_of_nonneg_left (hC _ hsub) (by norm_num)

end OMA.R_Erdos142_erdos_142_variants_lower_R42_H1_R3
