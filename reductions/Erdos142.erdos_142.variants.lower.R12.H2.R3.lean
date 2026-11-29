import OMAReductions.R_Erdos142_erdos_142_variants_lower_R12

namespace OMA.R_Erdos142_erdos_142_variants_lower_R12_H2_R3

open Erdos142 Filter Real

-- The discrete derivative of the cube of log has size O((log n)^2 / n).
-- A dyadic weighted summation bound for progression-free sets controls its mass.
def H1 : Prop :=
  ∀ k : ℕ, 4 ≤ k → ¬ Nat.Prime k → ∃ C : ℝ, ∀ A : Finset ℕ,
    (A : Set ℕ).IsAPOfLengthFree k →
    (∑ n ∈ A, (log ((n + 1 : ℕ) : ℝ) ^ 3 - log (n : ℝ) ^ 3)) ≤ C

-- Translate an extremizer against the weight on [0,N), clipping to that interval.
-- Each pair of points contributes once over at most 2N possible shifts.
def H2 : Prop :=
  ∀ k N : ℕ, 0 < N → ∀ w : ℕ → ℝ, ∃ B : Finset ℕ,
    B ⊆ Finset.range N ∧ (B : Set ℕ).IsAPOfLengthFree k ∧
    (r k N : ℝ) * (∑ n ∈ Finset.range N, w n) ≤
      (2 * (N : ℝ)) * (∑ n ∈ B, w n)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R12.H2 := by
  intro hMass hTranslate
  refine ⟨1, zero_lt_one, ?_⟩
  intro k hk hp
  obtain ⟨C, hC⟩ := hMass k hk hp
  have hLog : Tendsto (fun N : ℕ ↦ log (N : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop (1 : ℕ),
    hLog.eventually (eventually_ge_atTop (2 * C))] with N hN hLarge
  have hpos : 0 < log (N : ℝ) := log_pos (by exact_mod_cast hN)
  let f (n : ℕ) := log (n : ℝ) ^ 3
  obtain ⟨B, _, hFree, hAvg⟩ :=
    hTranslate k N (by omega) (fun n ↦ f (n + 1) - f n)
  rw [Finset.sum_range_sub f] at hAvg
  have hZero : f 0 = 0 := by simp [f]
  rw [hZero, sub_zero] at hAvg
  have hUpper := hAvg.trans (mul_le_mul_of_nonneg_left (hC B hFree) (by positivity))
  change (r k N : ℝ) * log (N : ℝ) ^ 3 ≤ 2 * (N : ℝ) * C at hUpper
  change 2 * C ≤ log (N : ℝ) at hLarge
  have hProd : (r k N : ℝ) * log (N : ℝ) ^ 2 * log (N : ℝ) ≤
      (N : ℝ) * log (N : ℝ) := calc
    _ = (r k N : ℝ) * log (N : ℝ) ^ 3 := by ring
    _ ≤ 2 * (N : ℝ) * C := hUpper
    _ = (N : ℝ) * (2 * C) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hLarge (by positivity)
  norm_num [Real.rpow_two]
  exact (le_div_iff₀ (sq_pos_of_pos hpos)).mpr ((le_of_mul_le_mul_right hProd hpos))

end OMA.R_Erdos142_erdos_142_variants_lower_R12_H2_R3
