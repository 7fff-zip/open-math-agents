import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R3_H3_R1_H2_R2
import Mathlib

-- Step Erdos396.erdos_396.R1.H2.R2.H2.R3.H2.R3.H3.R1.H2.R2.H1: hypothesis H1 of reduction Erdos396.erdos_396.R1.H2.R2.H2.R3.H2.R3.H3.R1.H2.R2
-- Credit: @weed1231
-- Write n = p^j q + r with r < p^j; the term is (2r)/p^j, which is 1 or 0.

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R3_H3_R1_H2_R2.H1 := by
  intro p n j hp
  have hq : 0 < p ^ j := pow_pos hp j
  have hr : n % p ^ j < p ^ j := Nat.mod_lt n hq
  have e : 2 * n = 2 * (n % p ^ j) + p ^ j * (2 * (n / p ^ j)) := by
    have := Nat.mod_add_div n (p ^ j)
    calc 2 * n = 2 * (n % p ^ j + p ^ j * (n / p ^ j)) := by rw [this]
      _ = _ := by ring
  rw [e, Nat.add_mul_div_left _ _ hq, Nat.add_sub_cancel]
  split_ifs with hc
  · exact Nat.div_eq_of_lt_le (by omega) (by omega)
  · exact Nat.div_eq_of_lt (by omega)
