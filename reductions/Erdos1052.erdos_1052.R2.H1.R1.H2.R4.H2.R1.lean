import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R4

/-! The simple shifts determine which repeated odd primes can divide the gcd.
The complementary shifts determine how much multiplicity is left at each such prime. -/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R4_H2_R1

open OMA.R_Erdos1052_erdos_1052_R2

/-- Bound the prime moduli for which a simple prime factor is congruent to minus one
and the modulus occurs repeatedly in the same unitary perfect number. -/
def H1 : Prop :=
  ∃ Q : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q ≠ 1)
    4 ≤ S.card → 2 ≤ R.card → 5 ≤ n.factorization 2 →
    ∀ q ∈ R, ∀ p ∈ S, q ∣ p + 1 → q ≤ Q

/-- For each fixed repeated odd prime, the shifts of the remaining components
outside S supply all but a bounded part of its multiplicity in n. -/
def H2 : Prop :=
  ∀ q : ℕ, ∃ D : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun r => r ≠ 2 ∧ n.factorization r ≠ 1)
    4 ≤ S.card → 2 ≤ R.card → 5 ≤ n.factorization 2 → q ∈ R →
    q ^ (n.factorization q - D) ∣ ∏ r ∈ n.primeFactors \ S, (1 + r ^ n.factorization r)

/-- Removing the simple components from the unitary divisor product gives an
exact criterion for a bound on their contribution at an odd prime. -/
private lemma complement_criterion {n q D : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hq : q.Prime) (hodd : q ≠ 2) :
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    (q ^ (n.factorization q - D) ∣ ∏ r ∈ n.primeFactors \ S, (1 + r ^ n.factorization r)) ↔
      (∏ p ∈ S, (p + 1)).factorization q ≤ D := by
  let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  let P := ∏ p ∈ S, (p + 1)
  let U := ∏ r ∈ n.primeFactors \ S, (1 + r ^ n.factorization r)
  change (q ^ (n.factorization q - D) ∣ U) ↔ P.factorization q ≤ D
  obtain ⟨hnpos, hsum⟩ := sum_udiv_of_isUnitaryPerfect hn
  rw [sum_udiv_eq_prod hnpos.ne'] at hsum
  have hshift : P = ∏ p ∈ S, (1 + p ^ n.factorization p) := by
    apply Finset.prod_congr rfl
    intro p hp
    rw [(Finset.mem_filter.mp hp).2.2, pow_one, add_comm]
  have hbalance : U * P = 2 * n := by
    rw [hshift]
    exact (Finset.prod_sdiff (Finset.filter_subset _ _)
      (f := fun r => 1 + r ^ n.factorization r)).trans hsum
  have hU : U ≠ 0 := Finset.prod_ne_zero_iff.mpr fun r _ => by positivity
  have hP : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p _ => Nat.succ_ne_zero p
  have hval := congrArg (fun m : ℕ => m.factorization q) hbalance
  rw [Nat.factorization_mul hU hP, Nat.factorization_mul two_ne_zero hnpos.ne',
    Finsupp.add_apply, Finsupp.add_apply, Nat.prime_two.factorization,
    Finsupp.single_eq_of_ne hodd, zero_add] at hval
  rw [hq.pow_dvd_iff_le_factorization hU]
  omega

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R4.H2 := by
  classical
  rintro ⟨Q, hQ⟩ hlocal
  choose D hD using hlocal
  let primes := (Finset.range (Q + 1)).filter Nat.Prime
  refine ⟨∏ q ∈ primes, q ^ D q, fun n hn hS hR ha => ?_⟩
  let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  let R := n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q ≠ 1)
  let c := ∏ q ∈ R, q ^ n.factorization q
  let T := S.filter (fun p => ¬ Nat.Coprime c (ordCompl[2] (p + 1)))
  let P := ∏ p ∈ S, (p + 1)
  let g := Nat.gcd c (∏ p ∈ T, ordCompl[2] (p + 1))
  change g ≤ ∏ q ∈ primes, q ^ D q
  have hc0 : c ≠ 0 := ppart_ne_zero (n := n) (S := R) (Finset.filter_subset _ _)
  have hg0 : g ≠ 0 := (Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero hc0)).ne'
  have hcore : g.primeFactors ⊆ R := by
    have h : g.primeFactors ⊆ c.primeFactors :=
      Nat.primeFactors_mono (Nat.gcd_dvd_left c _) hc0
    have heq : c.primeFactors = R := primeFactors_ppart (n := n) (Finset.filter_subset _ _)
    exact heq ▸ h
  have hgP : g ∣ P := by
    apply (Nat.gcd_dvd_right _ _).trans
    exact (Finset.prod_dvd_prod_of_dvd _ _ (fun p (_ : p ∈ T) => Nat.ordCompl_dvd (p + 1) 2)).trans
      (Finset.prod_dvd_prod_of_subset T S (fun p => p + 1) (Finset.filter_subset _ _))
  have hsupport : g.primeFactors ⊆ primes := by
    intro q hq
    have hprime := Nat.prime_of_mem_primeFactors hq
    have hdvd := (Nat.dvd_of_mem_primeFactors hq).trans hgP
    obtain ⟨p, hp, hqp⟩ := (hprime.prime.dvd_finsetProd_iff (S := S) (fun p => p + 1)).mp hdvd
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le
      (hQ n hn hS hR ha q (hcore hq) p hp hqp)), hprime⟩
  have hP0 : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p _ => Nat.succ_ne_zero p
  calc
    g = ∏ q ∈ g.primeFactors, q ^ g.factorization q := (prod_primeFactors_pow_self hg0).symm
    _ ≤ ∏ q ∈ g.primeFactors, q ^ D q := by
      apply Finset.prod_le_prod'
      intro q hq
      have hqr := hcore hq
      have hprime := Nat.prime_of_mem_primeFactors hq
      apply Nat.pow_le_pow_right hprime.pos
      exact ((Nat.factorization_le_iff_dvd hg0 hP0).mpr hgP q).trans
        ((complement_criterion hn hprime (Finset.mem_filter.mp hqr).2.1).mp
          (hD q n hn hS hR ha hqr))
    _ ≤ ∏ q ∈ primes, q ^ D q := by
      apply Finset.prod_le_prod_of_subset_of_one_le' hsupport
      intro q hq _
      exact Nat.one_le_pow _ _ (Finset.mem_filter.mp hq).2.pos

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R4_H2_R1
