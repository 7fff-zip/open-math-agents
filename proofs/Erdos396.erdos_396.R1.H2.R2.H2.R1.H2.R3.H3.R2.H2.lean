import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R3_H3_R2

/-! Carry modulus bound: p^j <= 2 * (n % p^j) implies p^j <= 2 * n. -/

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R3_H3_R2.H2 := by
  intro n p j _ _ h
  calc p ^ j ≤ 2 * (n % p ^ j) := h
    _ ≤ 2 * n := Nat.mul_le_mul_left 2 (Nat.mod_le n (p ^ j))
