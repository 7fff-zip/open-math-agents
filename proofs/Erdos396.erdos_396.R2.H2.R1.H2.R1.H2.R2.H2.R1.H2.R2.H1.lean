import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R2_H2_R1_H2_R2
import Mathlib

-- Step Erdos396.erdos_396.R2.H2.R1.H2.R1.H2.R2.H2.R1.H2.R2.H1: hypothesis H1 of reduction Erdos396.erdos_396.R2.H2.R1.H2.R1.H2.R2.H2.R1.H2.R2
-- Credit: @weed1231
-- Take j = 1: n % p = i and p <= 2 i.

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R2_H2_R1_H2_R2.H1 := by
  intro n p i h hp
  exact ⟨1, le_refl 1, by rw [pow_one, h]; exact hp⟩
