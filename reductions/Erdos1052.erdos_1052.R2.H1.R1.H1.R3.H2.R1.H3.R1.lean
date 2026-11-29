import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R3_H2_R1

/-!
# First-power and repeated-prime sources of seed divisors

An odd prime in both the seed and the odd numerator product occurs at least
twice in the unitary perfect number. Its second source comes from a different
odd prime, either to the first power or to a higher power.
-/

-- Credit: @proxical

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R3_H2_R1_H3_R1

open Finset

/-- Bound the simple seed primes in the repeated support supplied by a different
repeated odd prime power. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let z := 2 ^ n.factorization 2 + 1
    4 ≤ S.card → 3 ≤ n.factorization 2 → S.card + R.card ≤ n.factorization 2 + 1 →
    z ∣ n / 2 ^ n.factorization 2 →
    (∀ q ∈ R, q ^ n.factorization q ∣
      (1 + 2 ^ n.factorization 2) * (∏ r ∈ R.erase q, (1 + r ^ n.factorization r)) *
        (∏ p ∈ S, (1 + p))) →
    (∏ p ∈ R.filter (fun p => z.factorization p = 1 ∧
      ∃ q ∈ R.erase p, p ∣ 1 + q ^ n.factorization q), p) ≤ A

/-- Bound the simple seed primes in the repeated support supplied by a
first-power odd prime. Such a supplier is at least `2 * p - 1`. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let z := 2 ^ n.factorization 2 + 1
    4 ≤ S.card → 3 ≤ n.factorization 2 → S.card + R.card ≤ n.factorization 2 + 1 →
    z ∣ n / 2 ^ n.factorization 2 →
    (∀ q ∈ R, q ^ n.factorization q ∣
      (1 + 2 ^ n.factorization 2) * (∏ r ∈ R.erase q, (1 + r ^ n.factorization r)) *
        (∏ p ∈ S, (1 + p))) →
    (∏ p ∈ R.filter (fun p => z.factorization p = 1 ∧
      ∃ q ∈ S, 2 * p ∣ 1 + q), p) ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R3_H2_R1.H3 := by
  classical
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨A * B, ?_⟩
  intro n hn S R z Q hs ha hc hz hcross
  let T := z.primeFactors.filter (fun p => z.factorization p = 1 ∧ p ∣ Q)
  let U := R.filter (fun p => z.factorization p = 1 ∧
    ∃ q ∈ R.erase p, p ∣ 1 + q ^ n.factorization q)
  let V := R.filter (fun p => z.factorization p = 1 ∧
    ∃ q ∈ S, 2 * p ∣ 1 + q)
  change (∏ p ∈ T, p) ≤ A * B
  have hn0 : n ≠ 0 := hn.2.ne'
  have htwo : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    omega
  have hbalance : z * Q = 2 * n := by
    obtain ⟨_, hsum⟩ := OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn
    rw [OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hn0] at hsum
    simpa only [z, Q, add_comm (2 ^ n.factorization 2) 1,
      Finset.mul_prod_erase _ (fun q => 1 + q ^ n.factorization q) htwo] using hsum
  have hz0 : z ≠ 0 := by dsimp [z]; positivity
  have hQ0 : Q ≠ 0 := Finset.prod_ne_zero_iff.mpr fun q _ => by positivity
  have hT : T ⊆ U ∪ V := by
    intro p hp
    obtain ⟨hpz, hval, hpQ⟩ := Finset.mem_filter.mp hp
    have hprime := Nat.prime_of_mem_primeFactors hpz
    have hp2 : p ≠ 2 := by
      intro he
      subst p
      have hd := Nat.dvd_of_mem_primeFactors hpz
      have hadd : 2 ∣ 2 ^ n.factorization 2 := dvd_pow_self 2 (by omega)
      exact Nat.prime_two.not_dvd_one ((Nat.dvd_add_iff_right hadd).mpr hd)
    have hqval := (hprime.dvd_iff_one_le_factorization hQ0).mp hpQ
    have hvalbal := congrArg (fun x : ℕ => x.factorization p) hbalance
    simp only [Nat.factorization_mul hz0 hQ0, Nat.factorization_mul (by decide : 2 ≠ 0) hn0,
      Finsupp.add_apply, Nat.prime_two.factorization, Finsupp.single_apply, Ne.symm hp2,
      if_false, zero_add, hval] at hvalbal
    have hpR : p ∈ R := by
      apply Finset.mem_filter.mpr
      refine ⟨?_, hp2, by omega⟩
      rw [← Nat.support_factorization, Finsupp.mem_support_iff]
      omega
    obtain ⟨q, hq, hpq⟩ := (hprime.prime.dvd_finsetProd_iff _).mp hpQ
    obtain ⟨hq2, hqn⟩ := Finset.mem_erase.mp hq
    rcases eq_or_ne (n.factorization q) 1 with he | he
    · have hqS : q ∈ S := Finset.mem_filter.mpr ⟨hqn, hq2, he⟩
      have hqprime := Nat.prime_of_mem_primeFactors hqn
      have hEven : 2 ∣ 1 + q := by
        have hmod := hqprime.mod_two_eq_one_iff_ne_two.mpr hq2
        omega
      have hCoprime : Nat.Coprime 2 p :=
        (Nat.coprime_primes Nat.prime_two hprime).mpr hp2.symm
      have hpq' : p ∣ 1 + q := by simpa only [he, pow_one] using hpq
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr
        ⟨hpR, hval, q, hqS, hCoprime.mul_dvd_of_dvd_of_dvd hEven hpq'⟩)
    · have hqp : q ≠ p := by
        intro heq
        subst q
        have hv : p ∣ p ^ n.factorization p := dvd_pow_self p (by omega)
        exact hprime.not_dvd_one ((Nat.dvd_add_iff_left hv).mpr hpq)
      exact Finset.mem_union_left _ (Finset.mem_filter.mpr
        ⟨hpR, hval, q, Finset.mem_erase.mpr ⟨hqp, Finset.mem_filter.mpr ⟨hqn, hq2, he⟩⟩,
          hpq⟩)
  have hprimeR (p : ℕ) (hp : p ∈ R) : Nat.Prime p :=
    Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
  have hUV (p : ℕ) (hp : p ∈ U ∪ V) : 1 ≤ p := by
    rcases Finset.mem_union.mp hp with hu | hv
    · exact (hprimeR p (Finset.mem_filter.mp hu).1).one_lt.le
    · exact (hprimeR p (Finset.mem_filter.mp hv).1).one_lt.le
  have hprod : (∏ p ∈ T, p) ≤ (∏ p ∈ U, p) * (∏ p ∈ V, p) := by
    calc
      (∏ p ∈ T, p) ≤ ∏ p ∈ U ∪ V, p :=
        Finset.prod_le_prod_of_subset_of_one_le' hT (fun p hp _ => hUV p hp)
      _ ≤ (∏ p ∈ U, p) * (∏ p ∈ V, p) := by
        have hi : 1 ≤ ∏ p ∈ U ∩ V, p :=
          Finset.one_le_prod' fun p hp => hUV p (Finset.mem_union_left _ (Finset.mem_inter.mp hp).1)
        simpa only [mul_one, Finset.prod_union_inter] using
          (Nat.mul_le_mul_left (∏ p ∈ U ∪ V, p) hi)
  exact hprod.trans (Nat.mul_le_mul (hA n hn hs ha hc hz hcross) (hB n hn hs ha hc hz hcross))

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R3_H2_R1_H3_R1
