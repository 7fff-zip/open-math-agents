import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R3_H3_R2

-- Step Erdos396.erdos_396.R1.H2.R2.H2.R3.H2.R3.H3.R2.H1: hypothesis H1 of reduction Erdos396.erdos_396.R1.H2.R2.H2.R3.H2.R3.H3.R2
-- Credit: @dogaozden

namespace ODStep_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R3_H3_R2_H1

open EuclideanGeometry 
open scoped BigOperators Classical

theorem leaf : OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R3_H3_R2.H1 := by
  unfold OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R3_H3_R2.H1
  intro n p j hp
  have hP : 0 < p ^ j := pow_pos hp j
  have hdm := Nat.div_add_mod n (p ^ j)
  have hlt := Nat.mod_lt n hP
  have h1 : 2 * n / p ^ j < 2 * (n / p ^ j) + 2 := by
    rw [Nat.div_lt_iff_lt_mul hP]
    have e : (2 * (n / p ^ j) + 2) * p ^ j = 2 * (p ^ j * (n / p ^ j)) + 2 * p ^ j := by ring
    rw [e]
    omega
  omega

end ODStep_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R3_H3_R2_H1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R3_H3_R2.H1 := ODStep_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R3_H3_R2_H1.leaf
