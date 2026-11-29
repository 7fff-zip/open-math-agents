import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1_H2_R1_H3_R1
import Mathlib

/-! Sources of 31, 223 and 607. A prime s in {31, 223, 607} dividing n divides
2 n = ∏ (1 + p ^ e_p) (engine `OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul` on the parent chain),
so it divides some factor 1 + p ^ e_p. The factor 1 + 2 ^ a is impossible: 2 has odd order
5, 37 and 303 modulo 31, 223 and 607, so 2 ^ a = -1 would force 1 = -1 there. An odd prime
p < 2100 of n lies in {3, 5, 7, 19, 31, 223, 607} and is not in S, so e_p = 1, and none of
4, 6, 8, 20, 32, 224, 608 is divisible by 31, 223 or 607. Hence p is at least 2100. -/

theorem two_pow_not_dvd (s d : ℕ) (hs : 2 < s) (hodd : Odd d) (hd : 2 ^ d % s = 1) (a : ℕ) :
    ¬ s ∣ 1 + 2 ^ a := by
  intro h
  have h1 : ((1 + 2 ^ a : ℕ) : ZMod s) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr h
  have h2 : ((2 ^ d : ℕ) : ZMod s) = 1 := by
    rw [← ZMod.natCast_mod, hd, Nat.cast_one]
  push_cast at h1 h2
  have ha : (2 : ZMod s) ^ a = -1 := by linear_combination h1
  have h3 : (1 : ZMod s) = -1 := by
    calc (1 : ZMod s) = ((2 : ZMod s) ^ d) ^ a := by rw [h2, one_pow]
      _ = ((2 : ZMod s) ^ a) ^ d := by rw [← pow_mul, ← pow_mul, mul_comm]
      _ = -1 := by rw [ha, hodd.neg_one_pow]
  have h4 : ((2 : ℕ) : ZMod s) = 0 := by
    push_cast
    linear_combination h3
  rw [ZMod.natCast_eq_zero_iff] at h4
  have := Nat.le_of_dvd (by norm_num) h4
  omega

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1_H2_R1_H3_R1.H3 := by
  intro n hn S hS big excl s hs sn
  have n0 : n ≠ 0 := hn.2.ne'
  have prod := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  have sp : s.Prime := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl <;> norm_num
  have hdvd : s ∣ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) :=
    prod ▸ dvd_mul_of_dvd_right sn 2
  obtain ⟨p, pm, pd⟩ := (Prime.dvd_finsetProd_iff sp.prime _).mp hdvd
  refine ⟨p, pm, ?_, pd⟩
  by_contra hlt
  push Not at hlt
  have pp := Nat.prime_of_mem_primeFactors pm
  have pdn := Nat.dvd_of_mem_primeFactors pm
  have hpS := excl p pp pdn hlt
  by_cases p2 : p = 2
  · subst p2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl
    · exact two_pow_not_dvd 31 5 (by norm_num) (by decide) (by norm_num) _ pd
    · exact two_pow_not_dvd 223 37 (by norm_num) (by decide) (by norm_num) _ pd
    · exact two_pow_not_dvd 607 303 (by norm_num) (by decide)
        (by rw [show (303 : ℕ) = 101 * 3 from rfl, pow_mul]; norm_num) _ pd
  · have e1 : n.factorization p = 1 := by
      apply le_antisymm
      · by_contra hi
        push Not at hi
        have sq : p ^ 2 ∣ n := (pp.pow_dvd_iff_le_factorization n0).mpr hi
        have := big p ((hS p).mpr ⟨pp, p2, sq⟩)
        omega
      · exact pp.factorization_pos_of_dvd n0 pdn
    rw [e1, pow_one] at pd
    have key : ∀ q ∈ ({2,3,5,7,19,31,223,607} : Finset ℕ), q ≠ 2 →
        ∀ t ∈ ({31, 223, 607} : Finset ℕ), ¬ t ∣ 1 + q := by decide
    exact key p hpS p2 s hs pd
