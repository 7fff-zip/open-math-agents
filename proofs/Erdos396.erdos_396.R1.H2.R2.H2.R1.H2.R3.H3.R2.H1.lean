import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R3_H3_R2

/-! Floor doubling upper bound: (2 * n) / p^j - 2 * (n / p^j) <= 1. -/

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R3_H3_R2.H1 := by
  intro n p j hp
  have hpos : 0 < p ^ j := pow_pos hp j
  have h1 : p ^ j * (n / p ^ j) + n % p ^ j = n := Nat.div_add_mod n (p ^ j)
  have h2 : n % p ^ j < p ^ j := Nat.mod_lt n hpos
  have hlt : (2 * n) / p ^ j < 2 * (n / p ^ j) + 2 :=
    (Nat.div_lt_iff_lt_mul hpos).mpr (by linarith)
  omega
