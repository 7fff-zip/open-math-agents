import OMAReductions.R_Erdos142_erdos_142_variants_lower_R60

/-! A reduction via weighted reciprocal sums and averaging translated intervals. -/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R60_H3_R3

open Erdos142 Real Filter

/-- A uniform weighted reciprocal-sum bound. The weights are the successive
increments of a power of the logarithm, so their interval sums telescope. -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → (k % 7 = 5 ∨ k % 7 = 6) →
    ∃ η C : ℝ, 0 < η ∧ ∀ B : Finset ℕ, (B : Set ℕ).IsAPOfLengthFree k →
      (∑ n ∈ B, (log ((n : ℝ) + 2) ^ (1 + η) -
        log ((n : ℝ) + 1) ^ (1 + η))) ≤ C

/-- Weighted translation averaging. Translate an extremizer in [1,N] by
all shifts meeting [0,N). Each point visits each weight once across the
shifts, and intersecting a translate with the interval preserves freeness. -/
def H2 : Prop :=
  ∀ k N : ℕ, 3 ≤ k → 0 < N → ∀ F : ℕ → ℝ, Monotone F → F 0 = 0 →
    ∃ B : Finset ℕ, B ⊆ Finset.range N ∧ (B : Set ℕ).IsAPOfLengthFree k ∧
      (r k N : ℝ) * F N ≤ 2 * (N : ℝ) * ∑ n ∈ B, (F (n + 1) - F n)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R60.H3 := by
  intro hWeight hAverage k hk hmod
  obtain ⟨η, C, hη, hC⟩ := hWeight k hk hmod
  let F (n : ℕ) := log ((n : ℝ) + 1) ^ (1 + η)
  have hmono : Monotone F := by
    intro a b hab
    apply rpow_le_rpow (log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) a] : 1 ≤ (a : ℝ) + 1)) _ (by linarith)
    apply Real.log_le_log (by positivity)
    exact_mod_cast Nat.add_le_add_right hab 1
  have hzero : F 0 = 0 := by simp [F, Real.zero_rpow (by linarith : 1 + η ≠ 0)]
  have half : 0 < η / 2 := by linarith
  refine ⟨η / 2, half, ?_⟩
  have hlog : Tendsto (fun N : ℕ ↦ log (N : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop (1 : ℕ),
    ((tendsto_rpow_atTop half).comp hlog).eventually_ge_atTop (2 * C)] with N hN hlarge
  have hpos : 0 < log (N : ℝ) := log_pos (by exact_mod_cast hN)
  obtain ⟨B, _, hB, hav⟩ := hAverage k N (by omega) (by omega) F hmono hzero
  have hsum : (∑ n ∈ B, (F (n + 1) - F n)) ≤ C := by
    simpa [F, Nat.cast_add, add_assoc, show (1 : ℝ) + 1 = 2 by norm_num] using hC B hB
  have hcomp : log (N : ℝ) ^ (1 + η) ≤ F N := by
    apply rpow_le_rpow hpos.le _ (by linarith)
    exact Real.log_le_log (by positivity) (by linarith)
  have bound : (r k N : ℝ) * log (N : ℝ) ^ (1 + η) ≤ (N : ℝ) * (2 * C) := calc
    _ ≤ (r k N : ℝ) * F N := mul_le_mul_of_nonneg_left hcomp (by positivity)
    _ ≤ _ := hav.trans ((mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (by ring))
  change 2 * C ≤ log (N : ℝ) ^ (η / 2) at hlarge
  apply (le_div_iff₀ (rpow_pos_of_pos hpos _)).mpr
  apply le_of_mul_le_mul_right _ (rpow_pos_of_pos hpos (η / 2))
  rw [mul_assoc, ← rpow_add hpos, show 1 + η / 2 + η / 2 = 1 + η by ring]
  exact bound.trans (mul_le_mul_of_nonneg_left hlarge (by positivity))

end OMA.R_Erdos142_erdos_142_variants_lower_R60_H3_R3
