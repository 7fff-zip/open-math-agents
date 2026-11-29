import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R1_H2_R3_H3_R3
import Mathlib

-- Step Erdos396.erdos_396.R1.H2.R3.H2.R1.H2.R3.H3.R3.H3: hypothesis H3 of reduction Erdos396.erdos_396.R1.H2.R3.H2.R1.H2.R3.H3.R3
-- Credit: @mattdorman

namespace OMA.MD_Erdos396_erdos_396_R1_H2_R3_H2_R1_H2_R3_H3_R3_H3

theorem hC : ∀ n p j : ℕ, p.Prime → 1 ≤ n → p ^ j ≤ 2 * (n % p ^ j) → j ≤ Nat.log p (2 * n) := by
  intro n p j hp hn h
  have h1 : n % p ^ j ≤ n := Nat.mod_le _ _
  have h2 : p ^ j ≤ 2 * n := le_trans h (by omega)
  exact Nat.le_log_of_pow_le hp.one_lt h2

end OMA.MD_Erdos396_erdos_396_R1_H2_R3_H2_R1_H2_R3_H3_R3_H3

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R1_H2_R3_H3_R3.H3 := OMA.MD_Erdos396_erdos_396_R1_H2_R3_H2_R1_H2_R3_H3_R3_H3.hC
