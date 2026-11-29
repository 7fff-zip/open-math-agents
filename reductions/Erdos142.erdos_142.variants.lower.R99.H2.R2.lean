import OMAReductions.R_Erdos142_erdos_142_variants_lower_R99

/-!
The increments of a power of the logarithm telescope on a full interval.
Averaging over translations transfers this interval sum to a progression-free
set of large weighted mass. A bound for that mass then controls the extremal
density, with half of the excess exponent absorbing the length-dependent constant.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R99_H2_R2

open Erdos142 Filter Real

/-- A weighted reciprocal-sum bound for progression-free sets. The constant
may depend on the progression length, while the exponent is common to all lengths. -/
def H1 : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ k : ℕ, 3 ≤ k → 4 ≤ k % 7 → ∃ C : ℝ,
    ∀ A : Finset ℕ, (A : Set ℕ).IsAPOfLengthFree k →
      ∑ n ∈ A, (log ((n : ℝ) + 2) ^ (1 + δ) -
        log ((n : ℝ) + 1) ^ (1 + δ)) ≤ C

/-- Average translates of an extremal set against arbitrary nonnegative
weights on an interval. Each pair of points contributes once among at most
twice the interval length many shifts. -/
def H2 : Prop :=
  ∀ k N : ℕ, 2 ≤ k → 0 < N → ∀ w : ℕ → ℝ, (∀ n, 0 ≤ w n) →
    ∃ A ⊆ Finset.range N, (A : Set ℕ).IsAPOfLengthFree k ∧
      (r k N : ℝ) * (∑ n ∈ Finset.range N, w n) ≤
        (2 * (N : ℝ)) * ∑ n ∈ A, w n

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R99.H2 := by
  rintro ⟨δ, hδ, hmass⟩ havg
  refine ⟨δ / 2, by positivity, ?_⟩
  intro k hk hmod
  obtain ⟨C, hC⟩ := hmass k hk hmod
  let F (n : ℕ) : ℝ := log ((n : ℝ) + 1) ^ (1 + δ)
  have hstep (n : ℕ) : 0 ≤ F (n + 1) - F n := by
    apply sub_nonneg.mpr
    apply Real.rpow_le_rpow (log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n] : 1 ≤ (n : ℝ) + 1))
    · apply Real.log_le_log (by positivity)
      push_cast
      linarith
    · linarith
  have hF0 : F 0 = 0 := by
    simp [F, Real.zero_rpow (by linarith : (1 : ℝ) + δ ≠ 0)]
  have hlog : Tendsto (fun N : ℕ ↦ log (N : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hpow := (tendsto_rpow_atTop (by positivity : 0 < δ / 2)).comp hlog
  filter_upwards [hpow.eventually_ge_atTop (2 * C), eventually_gt_atTop (1 : ℕ)]
    with N hlarge hN
  change 2 * C ≤ log (N : ℝ) ^ (δ / 2) at hlarge
  obtain ⟨A, _, hfree, hA⟩ :=
    havg k N (by omega) (by omega) (fun n ↦ F (n + 1) - F n) hstep
  rw [Finset.sum_range_sub, hF0, sub_zero] at hA
  have hsum : ∑ n ∈ A, (F (n + 1) - F n) ≤ C := by
    simpa only [F, Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two] using hC A hfree
  have hlogpos : 0 < log (N : ℝ) := log_pos (by exact_mod_cast hN)
  have hFN : log (N : ℝ) ^ (1 + δ) ≤ F N := by
    apply Real.rpow_le_rpow hlogpos.le
    · apply Real.log_le_log (by positivity)
      linarith
    · linarith
  have hbound : (r k N : ℝ) * log (N : ℝ) ^ (1 + δ) ≤ (N : ℝ) * (2 * C) :=
    calc
      _ ≤ (r k N : ℝ) * F N := mul_le_mul_of_nonneg_left hFN (by positivity)
      _ ≤ _ := hA
      _ ≤ (2 * (N : ℝ)) * C := mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = _ := by ring
  apply (le_div_iff₀ (Real.rpow_pos_of_pos hlogpos _)).mpr
  apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos hlogpos (δ / 2))
  calc
    _ = (r k N : ℝ) * log (N : ℝ) ^ (1 + δ) := by
      rw [mul_assoc, ← Real.rpow_add hlogpos]
      congr 2
      ring
    _ ≤ _ := hbound
    _ ≤ _ := mul_le_mul_of_nonneg_left hlarge (by positivity)

end OMA.R_Erdos142_erdos_142_variants_lower_R99_H2_R2
