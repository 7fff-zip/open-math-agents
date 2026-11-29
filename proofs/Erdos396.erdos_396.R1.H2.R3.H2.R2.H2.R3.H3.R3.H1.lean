import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R3_H3_R3
import Mathlib

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R3_H3_R3.H1 := by
  intro n p j hp
  have hpj : 0 < p ^ j := pow_pos hp j
  rw [Nat.le_div_iff_mul_le hpj]
  have hmul : (n / p ^ j) * p ^ j ≤ n := Nat.div_mul_le_self n (p ^ j)
  nlinarith
