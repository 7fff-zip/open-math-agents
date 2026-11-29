import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R2_H3_R2
import Mathlib

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R2_H3_R2.H2 := by
  intro n p j _hp _hj hcarry
  have hle : n % p ^ j ≤ n := Nat.mod_le n (p ^ j)
  omega
