import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R1_H1_R3_H2_R2
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H1.R3.H2.R1.H1.R3.H2.R2.H1
-- Credit: @weed1231

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R1_H1_R3_H2_R2.H1 := by
  intro s hpos
  constructor
  · apply Finset.sum_le_sum
    intro p hp
    have hpR : (0 : ℚ) < (p : ℚ) := Nat.cast_pos.mpr (hpos p hp)
    exact one_div_le_one_div_of_le hpR (by linarith)
  · rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro p hp
    have hpR : (0 : ℚ) < (p : ℚ) := Nat.cast_pos.mpr (hpos p hp)
    have hp1 : (1 : ℚ) ≤ (p : ℚ) := Nat.one_le_cast.mpr (hpos p hp)
    rw [← mul_div_assoc]
    apply (div_le_div_iff₀ hpR (by positivity)).mpr
    linarith
