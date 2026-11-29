import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R3_H2_R3_H1_R2
import Mathlib

-- Step Erdos142.erdos_142.variants.lower.R1.H2.R2.H1.R3.H2.R3.H1.R2.H1
-- Credit: @weed1231

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R3_H2_R3_H1_R2.H1 := by
  intro k p hp hk F
  simp only [Fintype.expect_eq_sum_div_card, Fintype.card_fun,
    ZMod.card, Fintype.card_fin, Nat.cast_pow]
  rw [← Finset.sum_div, div_div, ← pow_succ, Nat.sub_add_cancel hk]
