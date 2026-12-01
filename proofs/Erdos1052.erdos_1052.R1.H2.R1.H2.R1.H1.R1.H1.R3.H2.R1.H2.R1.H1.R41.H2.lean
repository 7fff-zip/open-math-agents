import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3_H2_R1_H2_R1_H1_R41
import Mathlib

-- Step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R3.H2.R1.H2.R1.H1.R41.H2.
-- Let p be the smallest odd prime factor of a unitary perfect number n, and suppose p divides n
-- exactly once. The product formula prod (1 + q^e) = 2 n over the prime powers q^e exactly dividing
-- n (the lemma prod_eq_two_mul of the merged reduction Erdos1052.erdos_1052.R1.H2.R1) has p + 1
-- as one factor, so p + 1 divides 2 n. An odd prime r dividing p + 1 would then divide n, so r is
-- at least p; but p + 1 is even, so p + 1 = r k with k at least 2, and 2 r <= p + 1 < 2 p.
-- Hence p + 1 has no odd prime factor and is a power of 2.

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3_H2_R1_H2_R1_H1_R41.H2 := by
  intro n p hn hp hp2 hmin hfac
  have hn0 : n ≠ 0 := (Nat.mem_primeFactors.mp hp).2.2
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hprod := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.prod_eq_two_mul hn
  have hdvd : p + 1 ∣ 2 * n := by
    rw [← hprod]
    have h := Finset.dvd_prod_of_mem (fun q => 1 + q ^ n.factorization q) hp
    rw [hfac, pow_one, add_comm] at h
    exact h
  rcases Nat.eq_two_pow_or_exists_odd_prime_and_dvd (p + 1) with ⟨c, hc⟩ | ⟨r, hr, hrd, hrodd⟩
  · exact ⟨c, hc⟩
  · exfalso
    have hr2 : r ≠ 2 := fun h => by subst h; exact absurd hrodd (by decide)
    have hrn : r ∣ n := by
      rcases (Nat.Prime.dvd_mul hr).mp (hrd.trans hdvd) with h | h
      · exact absurd ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h) hr2
      · exact h
    have hpr : p ≤ r := hmin r (Nat.mem_primeFactors.mpr ⟨hr, hrn, hn0⟩) hr2
    have hpodd : Odd p := hpp.odd_of_ne_two hp2
    obtain ⟨k, hk⟩ := hrd
    have hk2 : 2 ≤ k := by
      rcases Nat.lt_or_ge k 2 with h | h
      · interval_cases k
        · omega
        · rw [mul_one] at hk
          rw [← hk] at hrodd
          exact absurd (hpodd.add_one) (Nat.not_even_iff_odd.mpr hrodd)
      · exact h
    have : r * 2 ≤ r * k := Nat.mul_le_mul_left r hk2
    have := hpp.two_le
    omega
