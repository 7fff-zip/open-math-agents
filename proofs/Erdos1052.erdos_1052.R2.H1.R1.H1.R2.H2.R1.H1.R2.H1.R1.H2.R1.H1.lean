import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H2_R1_H1_R2_H1_R1_H2_R1
import Mathlib

/-!
For a unitary perfect number n, the unitary divisor sum is the product of (1 + p^e) over p^e || n
and equals 2n (lemmas of the merged reduction Erdos1052.erdos_1052.R2). The exponent a of 2 in n is
at least 1: if a = 0, then a < 5 and the proved lemma small_two_exponent of that reduction gives
n = 6, 60 or 90, all even. Splitting off the factor 1 + 2^a, which is odd, and taking the exponent of
2 on both sides of (1 + 2^a) * (product over odd p) = 2n gives the sum of v2(1 + p^e) over the odd
primes of n equal to a + 1. Each odd p^e makes 1 + p^e even, so each term is at least 1 and the
number of odd primes of n is at most a + 1.
-/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H2_R1_H1_R2_H1_R1_H2_R1.H1 := by
  intro n hn
  obtain ⟨hpos, hsum⟩ := OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn
  have hn0 : n ≠ 0 := hpos.ne'
  have hprod : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
    rw [← OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hn0]
    exact hsum
  -- n is even: otherwise the 2-adic exponent is below 5, so n is 6, 60 or 90
  have ha : 1 ≤ n.factorization 2 := by
    by_contra h0
    have h0' : n.factorization 2 = 0 := by omega
    have hsmall := OMA.R_Erdos1052_erdos_1052_R2.small_two_exponent hn (by omega)
    have h2 : 2 ∣ n := by rcases hsmall with h | h | h <;> subst h <;> norm_num
    have := (Nat.prime_two.dvd_iff_one_le_factorization hn0).mp h2
    omega
  have h2mem : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, (Nat.prime_two.dvd_iff_one_le_factorization hn0).mpr ha, hn0⟩
  have hsplit : (1 + 2 ^ n.factorization 2) *
      ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) = 2 * n := by
    rw [Finset.mul_prod_erase n.primeFactors (fun p => 1 + p ^ n.factorization p) h2mem]
    exact hprod
  have hne : ∀ p ∈ n.primeFactors.erase 2, 1 + p ^ n.factorization p ≠ 0 := fun p _ => by omega
  have hodd2 : ¬ 2 ∣ 1 + 2 ^ n.factorization 2 := by
    obtain ⟨k, hk⟩ : 2 ∣ 2 ^ n.factorization 2 := dvd_pow_self 2 (by omega)
    omega
  have hval := congrArg (fun m => m.factorization 2) hsplit
  rw [Nat.factorization_mul (by omega) (Finset.prod_ne_zero_iff.mpr hne),
    Nat.factorization_mul (by norm_num) hn0, Nat.factorization_prod hne] at hval
  simp only [Finsupp.add_apply, Finsupp.coe_finsetSum, Finset.sum_apply,
    Nat.factorization_eq_zero_of_not_dvd hodd2, Nat.prime_two.factorization_self] at hval
  have hsumv : (∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2) =
      n.factorization 2 + 1 := by omega
  refine ⟨ha, hsumv, ?_⟩
  -- every odd prime power p^e makes 1 + p^e even
  have hone : ∀ p ∈ n.primeFactors.erase 2, 1 ≤ (1 + p ^ n.factorization p).factorization 2 := by
    intro p hp
    obtain ⟨hp2, hpf⟩ := Finset.mem_erase.mp hp
    have hpr := Nat.prime_of_mem_primeFactors hpf
    have hev : Even (1 + p ^ n.factorization p) := by
      rw [add_comm]
      exact ((hpr.odd_of_ne_two hp2).pow).add_one
    exact (Nat.prime_two.dvd_iff_one_le_factorization (hne p hp)).mp (even_iff_two_dvd.mp hev)
  calc (n.primeFactors.erase 2).card = ∑ p ∈ n.primeFactors.erase 2, 1 := by simp
    _ ≤ ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 :=
        Finset.sum_le_sum hone
    _ = n.factorization 2 + 1 := hsumv
