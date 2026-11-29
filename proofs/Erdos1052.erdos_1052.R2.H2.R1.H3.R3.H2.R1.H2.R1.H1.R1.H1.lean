import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H2_R1_H2_R1_H1_R1

-- Step Erdos1052.erdos_1052.R2.H2.R1.H3.R3.H2.R1.H2.R1.H1.R1.H1: 1 + p is a power of two with prime exponent (Mersenne) or has an odd prime factor next to its full power of two

namespace OMA.P_Erdos1052_mers

-- 1 + p = 2 ^ k * m with m odd: either m = 1 (then p = 2 ^ k - 1 is a Mersenne prime, so k is prime) or m has an odd prime factor.
theorem mers : ∀ p : ℕ, p.Prime → 2 ≤ (1 + p).factorization 2 →
    (1 + p = 2 ^ (1 + p).factorization 2 ∧ ((1 + p).factorization 2).Prime) ∨
    (∃ t : ℕ, t.Prime ∧ t ≠ 2 ∧ t * 2 ^ (1 + p).factorization 2 ∣ 1 + p) := by
  intro p hp hk
  have h0 : 1 + p ≠ 0 := by omega
  have hmul : 2 ^ (1 + p).factorization 2 * ((1 + p) / 2 ^ (1 + p).factorization 2) = 1 + p :=
    Nat.ordProj_mul_ordCompl_eq_self (1 + p) 2
  by_cases hm : (1 + p) / 2 ^ (1 + p).factorization 2 = 1
  · left
    rw [hm, mul_one] at hmul
    refine ⟨hmul.symm, ?_⟩
    have hP : (2 ^ (1 + p).factorization 2 - 1).Prime := by
      rw [hmul, Nat.add_sub_cancel_left]
      exact hp
    exact (Nat.prime_of_pow_sub_one_prime (by omega) hP).2
  · right
    obtain ⟨t, ht, htd⟩ := Nat.exists_prime_and_dvd hm
    refine ⟨t, ht, ?_, ?_⟩
    · intro h2
      rw [h2] at htd
      exact Nat.not_dvd_ordCompl Nat.prime_two h0 htd
    · have h := Nat.mul_dvd_mul_right htd (2 ^ (1 + p).factorization 2)
      rw [mul_comm ((1 + p) / 2 ^ (1 + p).factorization 2) (2 ^ (1 + p).factorization 2),
        hmul] at h
      exact h

end OMA.P_Erdos1052_mers

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H2_R1_H2_R1_H1_R1.H1 :=
  OMA.P_Erdos1052_mers.mers
