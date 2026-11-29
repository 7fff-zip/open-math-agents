import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R1_H3_R3

/-! Floor doubling lower bound: 2 * (n / p^j) <= (2 * n) / p^j. -/

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R1_H3_R3.H1 := by
  intro n p j hp
  have hpos : 0 < p ^ j := pow_pos hp j
  exact (Nat.le_div_iff_mul_le hpos).mpr (by
    have h := Nat.div_mul_le_self n (p ^ j)
    linarith)
