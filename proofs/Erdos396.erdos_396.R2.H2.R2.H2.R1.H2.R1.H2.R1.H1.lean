import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R1_H2_R1
-- Step Erdos396.erdos_396.R2.H2.R2.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos396.erdos_396.R2.H2.R2.H2.R1.H2.R1.H2.R1
-- Original proof: @weed1231

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R1_H2_R1.H1 := by
  intro p i r j h
  rw [pow_succ]
  constructor
  · contrapose!
    intro a
    nlinarith [Nat.mul_le_mul_left p (Nat.succ_le_of_lt a)]
  · intro a
    nlinarith [Nat.mul_le_mul_left p a]
