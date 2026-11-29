import OMAReductions.R_Erdos396_erdos_396_R3_H2_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1
import Mathlib

-- Step Erdos396.erdos_396.R3.H2.R1.H2.R2.H3.R1.H2.R1.H2.R1.H1.R1.H1: hypothesis H1 of reduction Erdos396.erdos_396.R3.H2.R1.H2.R2.H3.R1.H2.R1.H2.R1.H1.R1
-- Credit: @weed1231
-- Write n - i = p c, so n = p c + i with i < p, and take the residue modulo p.

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro n p i hip hin hdvd
  obtain ⟨c, hc⟩ := hdvd
  have hn : n = p * c + i := by omega
  rw [hn, Nat.mul_add_mod, Nat.mod_eq_of_lt hip]
