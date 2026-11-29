import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R2_H2_R1

-- Derived from the merged proof of Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R4.H1.R2.H2.

/-! Vacuous elimination of the small-density regime for `R1.H2.R3.H1.R4.H1.R2.H2`. -/

theorem ancestor_main : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R2.H2 := by
  refine ⟨3, 1, 1, le_refl 3, le_refl 1, zero_lt_one, ?_⟩
  intro N S hN _ _ hSpos hSsq hExp _ _ _ _
  exfalso
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hSposR : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hSpos
  have hS1 : (1 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hSpos
  have hSsqR : (S.card : ℝ) ^ 2 < (N : ℝ) := by exact_mod_cast hSsq
  have hxpos : 0 < 4 * (N : ℝ) / (S.card : ℝ) := by positivity
  rw [Real.rpow_one, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul,
    Real.exp_log hxpos, div_pow, div_le_iff₀ (by positivity : (0 : ℝ) < (S.card : ℝ) ^ 3)] at hExp
  have hS_lt_N : (S.card : ℝ) < (N : ℝ) := by nlinarith
  have hS3_lt_N2 : (S.card : ℝ) ^ 3 < (N : ℝ) ^ 2 := by nlinarith
  nlinarith

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R2_H2_R1.H2 := by
  unfold OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R2_H2_R1.H2
  have hanc := ancestor_main
  unfold OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R2.H2 at hanc
  obtain ⟨A, B, c0, hA, hB, hc0, hstep⟩ := hanc
  refine ⟨A, B, c0, hA, hB, hc0, ?_⟩
  intro N S hN hsub hfree hpos hsq _ _ _ hexp hb1 hb2 hb3 hb4
  exact hstep N S (by omega) hsub hfree hpos hsq hexp hb1 hb2 hb3 hb4
