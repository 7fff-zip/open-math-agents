import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R1_H1_R1_H2_R41
import Mathlib

/-!
# Erdős 1052, step R41.H3: Graham's lemma on the largest prime factor

Let `n` be a unitary perfect number and `P` its largest prime factor. By the product formula
`∏ (1 + q ^ e) = 2 n` over the prime powers `q ^ e` exactly dividing `n` (proved in reduction R2),
the prime `P` divides one factor `1 + q ^ e`. If `q = 2` this is `P ∣ 2 ^ a + 1`; if `q` is odd
with `e ≥ 2` it is the second alternative. An odd `q` with `e = 1` is impossible: `q + 1` is
even and `P` is odd (as `3 ≤ q ≤ P`), so `2 P ∣ q + 1 ≤ P + 1`.
-/

/-- Graham's lemma: the largest prime factor of a unitary perfect number divides `2 ^ a + 1`
or `1 + r ^ e` for an odd prime power `r ^ e` exactly dividing `n` with `e ≥ 2`. -/
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R1_H1_R1_H2_R41.H3 := by
  intro n P hn hP hmax
  obtain ⟨hpos, hsum⟩ := OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn
  rw [OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hpos.ne'] at hsum
  have hPp : P.Prime := Nat.prime_of_mem_primeFactors hP
  have hPn : P ∣ n := Nat.dvd_of_mem_primeFactors hP
  have hdvd : P ∣ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
    rw [hsum]
    exact Dvd.dvd.mul_left hPn 2
  obtain ⟨q, hq, hPq⟩ := (Prime.dvd_finsetProd_iff hPp.prime _).mp hdvd
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
  by_cases hq2 : q = 2
  · left
    subst hq2
    rw [← Nat.factorization_def n Nat.prime_two, add_comm]
    exact hPq
  · have hqle : q ≤ P := hmax q hq
    have he : 1 ≤ n.factorization q :=
      (hqp.dvd_iff_one_le_factorization hpos.ne').mp (Nat.dvd_of_mem_primeFactors hq)
    by_cases he2 : 2 ≤ n.factorization q
    · exact Or.inr ⟨q, hq, hq2, he2, hPq⟩
    · exfalso
      have he1 : n.factorization q = 1 := by omega
      rw [he1, pow_one] at hPq
      have hq3 : 3 ≤ q := by
        have := hqp.two_le
        omega
      obtain ⟨k, hk⟩ := hqp.odd_of_ne_two hq2
      have hP2 : P ≠ 2 := by omega
      have h2 : 2 ∣ 1 + q := ⟨k + 1, by omega⟩
      have hcop : Nat.Coprime 2 P := (Nat.coprime_primes Nat.prime_two hPp).mpr (Ne.symm hP2)
      have h2P : 2 * P ∣ 1 + q := hcop.mul_dvd_of_dvd_of_dvd h2 hPq
      have hle := Nat.le_of_dvd (by omega) h2P
      have := hPp.two_le
      omega

