import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n p i hp hin hdvd
  have hpos : 0 < n - i := by omega
  have hp_le_sub : p ≤ n - i := Nat.le_of_dvd hpos hdvd
  have hq_pos : 0 < (n - i) / p := Nat.div_pos hp_le_sub hp.pos
  exact ⟨by omega, hq_pos, (Nat.mul_div_cancel' hdvd).symm⟩
