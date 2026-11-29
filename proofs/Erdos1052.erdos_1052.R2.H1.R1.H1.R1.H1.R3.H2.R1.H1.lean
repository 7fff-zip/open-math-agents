import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H1_R3_H2_R1

-- Step Erdos1052.erdos_1052.R2.H1.R1.H1.R1.H1.R3.H2.R1.H1:
-- a unitary perfect number n has at most v2(n) + 1 odd prime factors.
--
-- Proof. The unitary divisor sum is the product of 1 + p^e over the exact prime powers of n
-- (sum_udiv_eq_prod of the root reduction R2), and it equals 2 n. Each odd prime power gives an
-- even factor, so 2^(number of odd primes) divides 2 n, whose 2-adic valuation is v2(n) + 1.

namespace OMAW1Count

theorem count (n : ℕ) (hn : Erdos1052.IsUnitaryPerfect n) :
    (n.primeFactors.erase 2).card ≤ n.factorization 2 + 1 := by
  obtain ⟨hpos, hsum⟩ := OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn
  have hn0 : n ≠ 0 := hpos.ne'
  have hbal : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
    rw [← OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hn0]
    exact hsum
  have h1 : ∏ _p ∈ n.primeFactors.erase 2, 2 ∣
      ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) := by
    apply Finset.prod_dvd_prod_of_dvd
    intro p hp
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hp
    have pp := Nat.prime_of_mem_primeFactors hmem
    have ho : Odd (p ^ n.factorization p) := (pp.odd_of_ne_two hne).pow
    obtain ⟨s, hs⟩ := ho
    exact ⟨s + 1, by omega⟩
  have h2 : ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) ∣
      ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) :=
    Finset.prod_dvd_prod_of_subset _ _ _ (Finset.erase_subset 2 n.primeFactors)
  have h3 : 2 ^ (n.primeFactors.erase 2).card ∣ 2 * n := by
    rw [← hbal, ← Finset.prod_const]
    exact h1.trans h2
  have h4 := (Nat.prime_two.pow_dvd_iff_le_factorization
    (Nat.mul_ne_zero two_ne_zero hn0)).mp h3
  have h5 : (2 * n).factorization 2 = n.factorization 2 + 1 := by
    rw [Nat.factorization_mul two_ne_zero hn0, Finsupp.add_apply,
      Nat.prime_two.factorization_self]
    omega
  omega

end OMAW1Count

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H1_R3_H2_R1.H1 := by
  intro n hn
  exact OMAW1Count.count n hn
