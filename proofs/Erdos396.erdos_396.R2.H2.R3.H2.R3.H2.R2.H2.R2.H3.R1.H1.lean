import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R2_H2_R2_H3_R1

-- Step Erdos396.erdos_396.R2.H2.R3.H2.R3.H2.R2.H2.R2.H3.R1.H1: hypothesis H1 of reduction Erdos396.erdos_396.R2.H2.R3.H2.R3.H2.R2.H2.R2.H3.R1
-- Credit: @dogaozden

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R2_H2_R2_H3_R1.H1 := by
  intro p n hp hd
  obtain ⟨r, hr⟩ := hd
  refine ⟨r + 1, by omega, ?_⟩
  have hm : n % p ^ (r + 1) = n % p ^ r + p ^ r * (n / p ^ r % p) := by
    rw [pow_succ]
    exact Nat.mod_mul
  rw [hm, pow_succ]
  calc p ^ r * p ≤ p ^ r * (2 * (n / p ^ r % p)) := Nat.mul_le_mul_left _ hr
    _ = 2 * (p ^ r * (n / p ^ r % p)) := by ring
    _ ≤ 2 * (n % p ^ r + p ^ r * (n / p ^ r % p)) := Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
