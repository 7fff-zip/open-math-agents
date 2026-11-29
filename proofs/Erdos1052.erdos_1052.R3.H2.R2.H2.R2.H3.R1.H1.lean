import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R2_H3_R1

-- Step Erdos1052.erdos_1052.R3.H2.R2.H2.R2.H3.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R3.H2.R2.H2.R2.H3.R1
-- Shorter proof (the first solve keeps its credit). Credit: @harrisonsmoove
-- The balance identity comes from ucnt1052_sum_all and ucnt1052_sum_eq_prod (merged reduction R3.H2.R2); each odd prime makes 1 + p^e even, so 2 to the number of odd primes divides 2 n.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R2_H3_R1.H1 := by
  intro n hn
  have h0 := hn.2
  have h : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
    rw [← OMA.R_Erdos1052_erdos_1052_R3_H2_R2.ucnt1052_sum_eq_prod n h0,
      OMA.R_Erdos1052_erdos_1052_R3_H2_R2.ucnt1052_sum_all n h0, hn.1]
    ring
  have : 2 ^ (n.primeFactors.erase 2).card ∣ 2 * n := by
    rw [← h, ← Finset.prod_const]
    exact (Finset.prod_dvd_prod_of_dvd _ _ fun p hp => even_iff_two_dvd.1 (odd_one.add_odd
      ((Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)).odd_of_ne_two
        (Finset.ne_of_mem_erase hp)).pow)).trans
      (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.erase_subset _ _))
  have h2 := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : 2 * n ≠ 0)).1 this
  rw [Nat.factorization_mul (by omega : 2 ≠ 0) (by omega : n ≠ 0)] at h2
  simp [Nat.prime_two.factorization_self] at h2
  omega
