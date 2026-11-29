import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R2_H3_R2
import Mathlib

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R2_H3_R2.H1 := by
  intro n p j hp
  have hpj : 0 < p ^ j := pow_pos hp j
  have hdiv := Nat.div_add_mod n (p ^ j)
  have hmod := Nat.mod_lt n hpj
  have hlt : 2 * n < (2 * (n / p ^ j) + 2) * p ^ j := by nlinarith
  have hq : (2 * n) / p ^ j < 2 * (n / p ^ j) + 2 := (Nat.div_lt_iff_lt_mul hpj).mpr hlt
  omega
