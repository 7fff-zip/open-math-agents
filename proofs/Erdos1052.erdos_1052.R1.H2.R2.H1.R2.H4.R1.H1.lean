import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R2_H1_R2_H4_R1

-- Step Erdos1052.erdos_1052.R1.H2.R2.H1.R2.H4.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R2.H1.R2.H4.R1
-- Shorter proof (the first solve keeps its credit). Credit: @harrisonsmoove
-- two_dvd_of_isUnitaryPerfect and two_pow_add_one_dvd_two_mul (merged reduction R1.H2.R2) give 1 <= v and 2^v + 1 divides 2 n = 2^(v+1) (n / 2^v); 2^v + 1 is odd, hence coprime to 2^(v+1).

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H1_R2_H4_R1.H1 := by
  intro n hn
  have h1 := OMA.R_Erdos1052_erdos_1052_R1_H2_R2.two_dvd_of_isUnitaryPerfect hn
  have h2 := OMA.R_Erdos1052_erdos_1052_R1_H2_R2.two_pow_add_one_dvd_two_mul hn
  have ho : Odd (2 ^ padicValNat 2 n + 1) := (Even.pow_of_ne_zero even_two (by omega)).add_one
  refine ⟨h1, ?_, ho⟩
  rw [show 2 * n = 2 ^ (padicValNat 2 n + 1) * (n / 2 ^ padicValNat 2 n) by
    rw [pow_succ, mul_comm _ 2, mul_assoc, Nat.mul_div_cancel' pow_padicValNat_dvd]] at h2
  exact ((Nat.coprime_two_right.2 ho).pow_right _).dvd_of_dvd_mul_left h2
