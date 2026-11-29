import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R2_H2_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R2.H2.R1.H3: hypothesis H3 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R2.H2.R1
-- Credit: @jeongminl
-- With a = 2^v * m, the element y = 2^m of ZMod r satisfies y^(2^v) = -1, so y has order exactly 2^(v+1),
-- which divides r - 1. If r were 7 mod 8, then 2 would be a square, so 2^(r/2) = 1 with r/2 odd,
-- giving (2^a)^(r/2) = 1 and also (-1)^(r/2) = -1.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R2_H2_R1.H3 := by
  intro a r ha hr h3 hdvd
  have : Fact r.Prime := ⟨hr⟩
  have : Fact (2 < r) := ⟨by omega⟩
  have hpow : (2 : ZMod r) ^ a = -1 := by
    have h0 : ((2 ^ a + 1 : ℕ) : ZMod r) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    push_cast at h0
    exact eq_neg_of_add_eq_zero_left h0
  have hm1 : (-1 : ZMod r) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  constructor
  · have ham : 2 ^ a.factorization 2 * (a / 2 ^ a.factorization 2) = a :=
      Nat.ordProj_mul_ordCompl_eq_self a 2
    have hyv : ((2 : ZMod r) ^ (a / 2 ^ a.factorization 2)) ^ 2 ^ a.factorization 2 = -1 := by
      rw [← pow_mul, mul_comm, ham]; exact hpow
    have hnot : ¬ ((2 : ZMod r) ^ (a / 2 ^ a.factorization 2)) ^ 2 ^ a.factorization 2 = 1 := by
      rw [hyv]; exact ZMod.neg_one_ne_one
    have hfin : ((2 : ZMod r) ^ (a / 2 ^ a.factorization 2)) ^ 2 ^ (a.factorization 2 + 1) = 1 := by
      rw [pow_succ, pow_mul, hyv]; norm_num
    have hord := orderOf_eq_prime_pow hnot hfin
    have hy0 : (2 : ZMod r) ^ (a / 2 ^ a.factorization 2) ≠ 0 := by
      intro h0
      rw [h0, zero_pow (by positivity)] at hyv
      exact hm1 hyv.symm
    have hdiv := ZMod.orderOf_dvd_card_sub_one hy0
    rwa [hord] at hdiv
  · intro h7
    have hsq : IsSquare (2 : ZMod r) := (ZMod.exists_sq_eq_two_iff (by omega)).mpr (Or.inr h7)
    have h20 : (2 : ZMod r) ≠ 0 := by
      intro h
      rw [h, zero_pow (by omega)] at hpow
      exact hm1 hpow.symm
    have he : (2 : ZMod r) ^ (r / 2) = 1 := (ZMod.euler_criterion r h20).mp hsq
    have hodd : Odd (r / 2) := by
      rw [Nat.odd_iff]; omega
    have h1 : ((2 : ZMod r) ^ a) ^ (r / 2) = -1 := by rw [hpow, hodd.neg_one_pow]
    have h2 : ((2 : ZMod r) ^ a) ^ (r / 2) = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, he, one_pow]
    exact ZMod.neg_one_ne_one (h1.symm.trans h2)
