import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R2_H2_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R2.H2.R1.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R2.H2.R1
-- Credit: @jeongminl
-- A prime p ≥ 5 is odd and not divisible by 3, so p mod 12 is 1, 5, 7 or 11; the rest is arithmetic mod 12.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R2_H2_R1.H2 := by
  intro p hp h5
  have h2 : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with h | h
    · omega
    · exact h
  have h3 : p % 3 ≠ 0 := by
    intro h
    have hdvd : 3 ∣ p := Nat.dvd_of_mod_eq_zero h
    have heq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp hdvd
    omega
  refine ⟨by omega, fun h => by omega, fun h => by omega⟩
