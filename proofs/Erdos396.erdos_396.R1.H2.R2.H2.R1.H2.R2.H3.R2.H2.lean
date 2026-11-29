import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R2_H3_R2

-- Step Erdos396.erdos_396.R1.H2.R2.H2.R1.H2.R2.H3.R2.H2: hypothesis H2 of reduction Erdos396.erdos_396.R1.H2.R2.H2.R1.H2.R2.H3.R2
-- Credit: @dogaozden

namespace ODStep_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R2_H3_R2_H2

open EuclideanGeometry 
open scoped BigOperators Classical

theorem leaf : OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R2_H3_R2.H2 := by
  unfold OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R2_H3_R2.H2
  intro n p j hp hj hle
  exact hle.trans (Nat.mul_le_mul_left 2 (Nat.mod_le n _))

end ODStep_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R2_H3_R2_H2

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R2_H3_R2.H2 := ODStep_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R2_H3_R2_H2.leaf
