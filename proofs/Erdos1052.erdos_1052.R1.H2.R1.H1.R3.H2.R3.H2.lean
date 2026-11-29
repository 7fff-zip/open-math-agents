import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H2_R3

/-!
# Proof of Erdos1052.erdos_1052.R1.H2.R1.H1.R3.H2.R3.H2

Non-squarefreeness of `n / 2 ^ a` produces an odd prime `p` with `p ^ 2 ∣ n` (`S.Nonempty`);
every prime dividing `2 ^ a + 1` is odd and divides `2 * n`, hence lies in `n.primeFactors.erase 2`;
and positivity of `(2 ^ a)⁻¹` times the odd abundancy product forces that product below `2`.
Credit: @Cameron-Lyons (adapting `prod_eq_two_mul` by @adammcarter, over R3 by @DPS0340 and @Narden91).
-/

section

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H2_R3.H2 := by
  intro n hn hnsq ha1 S hS hrat
  let a := padicValNat 2 n
  have hpos : 0 < n := hn.2
  have hfac2 : n.factorization 2 = a := Nat.factorization_def n Nat.prime_two
  have hSne : S.Nonempty := by
    by_contra h0
    apply hnsq
    rw [Nat.squarefree_iff_prime_squarefree]
    intro p hp hpp
    have h2_ndvd_odd : ¬ 2 ∣ n / 2 ^ a := Nat.not_dvd_ordCompl Nat.prime_two hpos.ne'
    have hp_dvd_odd : p ∣ n / 2 ^ a := (dvd_mul_right p p).trans hpp
    have hp2 : p ≠ 2 := fun h2 => h2_ndvd_odd (h2 ▸ hp_dvd_odd)
    have hsq_n : p ^ 2 ∣ n := by
      rw [sq]
      exact hpp.trans (Nat.div_dvd_of_dvd (Nat.ordProj_dvd n 2))
    exact h0 ⟨p, (hS p).mpr ⟨hp, hp2, hsq_n⟩⟩
  have hsub : (2 ^ a + 1).primeFactors ⊆ n.primeFactors.erase 2 := by
    intro p hp_pf
    obtain ⟨hp, hp_dvd, _⟩ := Nat.mem_primeFactors.mp hp_pf
    have hp2 : p ≠ 2 := by
      rintro rfl
      have h2pow : 2 ∣ 2 ^ a := dvd_pow_self 2 (by omega)
      exact Nat.prime_two.not_dvd_one ((Nat.dvd_add_iff_right h2pow).mpr hp_dvd)
    have h2_in : 2 ∈ n.primeFactors := by
      rw [← Nat.support_factorization, Finsupp.mem_support_iff]
      omega
    have hbal : ∏ q ∈ n.primeFactors, (1 + q ^ n.factorization q) = 2 * n := prod_eq_two_mul hn
    have h12_dvd : 2 ^ a + 1 ∣ 2 * n := by
      rw [← hbal, add_comm, ← hfac2]
      exact Finset.dvd_prod_of_mem (fun q => 1 + q ^ n.factorization q) h2_in
    have hp_dvd_2n : p ∣ 2 * n := hp_dvd.trans h12_dvd
    have hp_dvd_n : p ∣ n := (hp.dvd_mul.mp hp_dvd_2n).resolve_left fun hd2 =>
      hp2 (((Nat.dvd_prime Nat.prime_two).mp hd2).resolve_left hp.ne_one)
    exact Finset.mem_erase.mpr ⟨hp2, Nat.mem_primeFactors.mpr ⟨hp, hp_dvd_n, hpos.ne'⟩⟩
  have hlt2 : ∏ p ∈ n.primeFactors.erase 2, (1 + ((p : ℚ) ^ n.factorization p)⁻¹) < 2 := by
    set X : ℚ := ∏ p ∈ n.primeFactors.erase 2, (1 + ((p : ℚ) ^ n.factorization p)⁻¹)
    have hXpos : 0 < X := Finset.prod_pos fun p _ => by positivity
    have hinv_pos : (0 : ℚ) < ((2 : ℚ) ^ a)⁻¹ := by positivity
    have hmul_pos : 0 < ((2 : ℚ) ^ a)⁻¹ * X := mul_pos hinv_pos hXpos
    have hexp : X + ((2 : ℚ) ^ a)⁻¹ * X = 2 := by linear_combination hrat
    linarith
  exact ⟨hSne, hsub, hlt2⟩

end
