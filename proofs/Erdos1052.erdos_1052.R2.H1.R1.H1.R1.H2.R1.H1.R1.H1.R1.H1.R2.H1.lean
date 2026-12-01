import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R2

/-!
Step H1 of reduction Erdos1052.erdos_1052.R2.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H1.R2.

For a unitary perfect number n with a = v_2(n), the unitary divisor sum gives
(1 + 2^a) * prod over odd p of (1 + p^(v_p n)) = 2n. The value a is at least 1,
since small_two_exponent (reduction R2) puts every n with a < 5 in {6, 60, 90}.
Then 1 + 2^a is odd and coprime to 2^(a+1), so it divides n / 2^a, and every
prime factor of 1 + 2^a is an odd prime factor of n. The unitary divisor product
formula and small_two_exponent are theorems of the ancestor reduction
Erdos1052.erdos_1052.R2 on main.
-/

open OMA.R_Erdos1052_erdos_1052_R2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R2.H1 := by
  intro n hn
  obtain ⟨hpos, hsum⟩ := sum_udiv_of_isUnitaryPerfect hn
  rw [sum_udiv_eq_prod hpos.ne'] at hsum
  have ha1 : 1 ≤ n.factorization 2 := by
    by_contra h
    have h6 := small_two_exponent hn (by omega)
    have h2n : 2 ∣ n := by rcases h6 with h6 | h6 | h6 <;> subst h6 <;> norm_num
    have := Nat.prime_two.factorization_pos_of_dvd hpos.ne' h2n
    omega
  have h2 : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    omega
  have hodd : Odd (1 + 2 ^ n.factorization 2) := by
    obtain ⟨k, hk⟩ : ∃ k, n.factorization 2 = k + 1 := ⟨n.factorization 2 - 1, by omega⟩
    rw [hk, pow_succ]
    exact ⟨2 ^ k, by ring⟩
  have hcop : Nat.Coprime (1 + 2 ^ n.factorization 2) (2 * 2 ^ n.factorization 2) := by
    rw [← pow_succ']
    exact Nat.Coprime.pow_right _ (hodd.coprime_two_right)
  rw [← Finset.mul_prod_erase n.primeFactors (fun p => 1 + p ^ n.factorization p) h2] at hsum
  have hn2 := Nat.ordProj_mul_ordCompl_eq_self n 2
  have hdvd : 1 + 2 ^ n.factorization 2 ∣ (2 * 2 ^ n.factorization 2) * (n / 2 ^ n.factorization 2) := by
    refine ⟨∏ x ∈ n.primeFactors.erase 2, (1 + x ^ n.factorization x), ?_⟩
    rw [mul_assoc, hn2]
    exact hsum.symm
  have hm : 1 + 2 ^ n.factorization 2 ∣ n / 2 ^ n.factorization 2 :=
    Nat.Coprime.dvd_of_dvd_mul_left hcop hdvd
  refine ⟨hm, fun r hr hrd => ?_⟩
  have hrn : r ∣ n := (hrd.trans hm).trans (Nat.div_dvd_of_dvd (Nat.ordProj_dvd n 2))
  have hr2 : r ≠ 2 := by
    rintro rfl
    exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr hrd)
  exact Finset.mem_erase.mpr ⟨hr2, Nat.mem_primeFactors.mpr ⟨hr, hrn, hpos.ne'⟩⟩
