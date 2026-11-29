import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R4_H2_R2

-- Step Erdos1052.erdos_1052.R3.H2.R4.H2.R2.H1: lifting the exponent for (2 ^ (p - 1)) ^ (2 a) - 1, which 1 + 2 ^ a divides; the prime 2 contributes nothing

namespace OMA.P_Erdos1052_ltebound

-- Lifting the exponent for (2 ^ (p - 1)) ^ (2 a) - 1, a multiple of 1 + 2 ^ a; p = 2 contributes nothing.
theorem ltebound : ∀ p a : ℕ, p.Prime → 0 < a →
    (1 + 2 ^ a).factorization p ≤ (2 ^ (p - 1) - 1).factorization p + a.factorization p := by
  intro p a hp ha
  by_cases hp2 : p = 2
  · subst hp2
    have h : ¬ 2 ∣ 1 + 2 ^ a := by
      obtain ⟨k, hk⟩ : 2 ∣ 2 ^ a := dvd_pow_self 2 ha.ne'
      omega
    rw [Nat.factorization_eq_zero_of_not_dvd h]
    exact Nat.zero_le _
  haveI : Fact p.Prime := ⟨hp⟩
  have hodd : Odd p := hp.odd_of_ne_two hp2
  have hp1 : p - 1 ≠ 0 := by
    have := hp.two_le
    omega
  have hx1 : 1 < 2 ^ (p - 1) := Nat.one_lt_two_pow hp1
  have hnd2 : ¬ p ∣ 2 := by
    intro h
    have := Nat.le_of_dvd (by norm_num) h
    have := hp.two_le
    omega
  have hndx : ¬ p ∣ 2 ^ (p - 1) := fun h => hnd2 (hp.dvd_of_dvd_pow h)
  have hfer : p ∣ 2 ^ (p - 1) - 1 := by
    have hco : Nat.Coprime 2 p := by
      rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
      exact hnd2
    have h := Nat.ModEq.pow_totient hco
    rw [Nat.totient_prime hp] at h
    exact (Nat.modEq_iff_dvd' hx1.le).mp h.symm
  have hl := padicValNat.pow_sub_pow hodd hx1 hfer hndx (n := 2 * a) (by omega)
  rw [one_pow] at hl
  have h2a : padicValNat p (2 * a) = padicValNat p a := by
    rw [padicValNat.mul (by norm_num) ha.ne', padicValNat.eq_zero_of_not_dvd hnd2, zero_add]
  rw [h2a] at hl
  have hbig : 1 < (2 ^ (p - 1)) ^ (2 * a) := Nat.one_lt_pow (by omega) hx1
  have hdv : 1 + 2 ^ a ∣ (2 ^ (p - 1)) ^ (2 * a) - 1 := by
    have e : (2 ^ (p - 1)) ^ (2 * a) = ((2 ^ a) ^ 2) ^ (p - 1) := by
      rw [← pow_mul, ← pow_mul, ← pow_mul]
      congr 1
      ring
    have h1 : (2 ^ a) ^ 2 - 1 ^ 2 ∣ ((2 ^ a) ^ 2) ^ (p - 1) - (1 ^ 2) ^ (p - 1) :=
      Nat.sub_dvd_pow_sub_pow _ _ _
    rw [Nat.sq_sub_sq, one_pow, one_pow] at h1
    rw [e, add_comm]
    exact (Dvd.intro _ rfl).trans h1
  have hz1 : 1 + 2 ^ a ≠ 0 := by positivity
  have hz2 : (2 ^ (p - 1)) ^ (2 * a) - 1 ≠ 0 := by omega
  have hle := (Nat.factorization_le_iff_dvd hz1 hz2).mpr hdv p
  rw [Nat.factorization_def _ hp, Nat.factorization_def _ hp] at hle
  rw [Nat.factorization_def _ hp, Nat.factorization_def _ hp, Nat.factorization_def _ hp]
  omega

end OMA.P_Erdos1052_ltebound

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R4_H2_R2.H1 :=
  OMA.P_Erdos1052_ltebound.ltebound
