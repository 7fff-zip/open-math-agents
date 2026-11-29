import OMAReductions.R_Erdos142_erdos_142_variants_lower_R99

/-! Translation averaging tests an extremal set against the first differences
of a logarithmic power. Their sum telescopes, and half the excess exponent
absorbs the mass bound for each fixed progression length. -/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R99_H2_R1

open Erdos142 Filter Real
open scoped BigOperators

/-- Bounded weighted reciprocal mass on finite progression-free sets.
The weight is the first difference of a power of the logarithm. -/
def H1 : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ k : ℕ, 3 ≤ k → 4 ≤ k % 7 →
    ∃ C : ℝ, ∀ A : Finset ℕ, (A : Set ℕ).IsAPOfLengthFree k →
      ∑ n ∈ A, (log ((n + 1 : ℕ) : ℝ) ^ (1 + δ) - log (n : ℝ) ^ (1 + δ)) ≤ C

/-- Finite translation averaging. Intersect each integer translate of an extremal
set with the range. Each point of the range is covered once per original point,
and all nonempty intersections occur among at most twice the range length shifts. -/
def H2 : Prop :=
  ∀ k N : ℕ, 0 < N → ∀ w : ℕ → ℝ,
    ∃ A ⊆ Finset.range N, (A : Set ℕ).IsAPOfLengthFree k ∧
      (r k N : ℝ) * (∑ n ∈ Finset.range N, w n) ≤
        (2 * (N : ℝ)) * (∑ n ∈ A, w n)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R99.H2 := by
  rintro ⟨δ, hδ, hmass⟩ havg
  have hhalf : 0 < δ / 2 := half_pos hδ
  refine ⟨δ / 2, hhalf, ?_⟩
  intro k hk hmod
  obtain ⟨C, hC⟩ := hmass k hk hmod
  let F (n : ℕ) : ℝ := log (n : ℝ) ^ (1 + δ)
  have hzero : F 0 = 0 := by simp [F, zero_rpow (by linarith : 1 + δ ≠ 0)]
  have hlog : Tendsto (fun n : ℕ ↦ log (n : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlarge : ∀ᶠ n : ℕ in atTop, 2 * C ≤ log (n : ℝ) ^ (δ / 2) :=
    ((tendsto_rpow_atTop hhalf).comp hlog).eventually_ge_atTop _
  filter_upwards [hlarge, hlog.eventually_gt_atTop 0, eventually_gt_atTop (0 : ℕ)]
    with N hscale hpos hN
  obtain ⟨A, _, hA, hsum⟩ := havg k N hN (fun n ↦ F (n + 1) - F n)
  rw [Finset.sum_range_sub, hzero, sub_zero] at hsum
  have hbound : (r k N : ℝ) * F N ≤ (N : ℝ) * log (N : ℝ) ^ (δ / 2) := calc
    _ ≤ (2 * (N : ℝ)) * (∑ n ∈ A, (F (n + 1) - F n)) := hsum
    _ ≤ (2 * (N : ℝ)) * C := mul_le_mul_of_nonneg_left (hC A hA) (by positivity)
    _ = (N : ℝ) * (2 * C) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hscale (by positivity)
  have hsplit : F N = log (N : ℝ) ^ (1 + δ / 2) * log (N : ℝ) ^ (δ / 2) := by
    rw [← rpow_add hpos]
    unfold F
    congr 1
    ring
  rw [hsplit, ← mul_assoc] at hbound
  exact (le_div_iff₀ (rpow_pos_of_pos hpos _)).mpr
    (le_of_mul_le_mul_right hbound (rpow_pos_of_pos hpos _))

end OMA.R_Erdos142_erdos_142_variants_lower_R99_H2_R1
