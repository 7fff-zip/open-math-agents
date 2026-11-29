import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R5

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R5_H3_R1

open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul finite_card_primeFactors)

/-- Bound the number of prime factors when a single term of the unitary divisor
product supplies the repeated least odd prime. -/
def H1 : Prop :=
  ∃ K : ℕ, ∀ n p q : ℕ, Erdos1052.IsUnitaryPerfect n → p ∈ n.primeFactors → p ≠ 2 →
    (∀ r ∈ n.primeFactors, r ≠ 2 → p ≤ r) → q ∈ n.primeFactors →
    p ^ 2 ∣ 1 + q ^ n.factorization q →
    (∀ r ∈ n.primeFactors, r ≠ q → ¬ p ∣ 1 + r ^ n.factorization r) →
    n.primeFactors.card ≤ K

/-- Bound the number of prime factors when two distinct terms of the unitary
divisor product supply the least odd prime. In 90 the terms are 1 + 2 and 1 + 5. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ n p q r : ℕ, Erdos1052.IsUnitaryPerfect n → p ∈ n.primeFactors → p ≠ 2 →
    (∀ s ∈ n.primeFactors, s ≠ 2 → p ≤ s) → q ∈ n.primeFactors → r ∈ n.primeFactors →
    r ≠ q → p ∣ 1 + q ^ n.factorization q → p ∣ 1 + r ^ n.factorization r →
    n.primeFactors.card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R5.H3 := by
  rintro ⟨K₁, h₁⟩ ⟨K₂, h₂⟩
  have hfin := (Set.finite_Iic (max K₁ K₂)).biUnion fun k _ => finite_card_primeFactors k
  obtain ⟨A, hA⟩ := (hfin.image (padicValNat 2)).bddAbove
  refine ⟨A, ?_⟩
  intro n p hn hp hp2 hmin he
  apply hA
  refine ⟨n, Set.mem_biUnion (x := n.primeFactors.card) (Set.mem_Iic.mpr ?_) ⟨hn, rfl⟩, rfl⟩
  let f := fun q : ℕ => 1 + q ^ n.factorization q
  have hprime := Nat.prime_of_mem_primeFactors hp
  have hsq : p ^ 2 ∣ ∏ q ∈ n.primeFactors, f q := by
    change p ^ 2 ∣ ∏ q ∈ n.primeFactors, (1 + q ^ n.factorization q)
    rw [prod_eq_two_mul hn]
    exact dvd_mul_of_dvd_right ((hprime.pow_dvd_iff_le_factorization hn.2.ne').mpr he) 2
  obtain ⟨q, hq, hdq⟩ := (hprime.prime.dvd_finsetProd_iff f).mp
    ((dvd_pow_self p (by decide : 2 ≠ 0)).trans hsq)
  by_cases hrest : p ∣ ∏ r ∈ n.primeFactors.erase q, f r
  · obtain ⟨r, hr, hdr⟩ := (hprime.prime.dvd_finsetProd_iff f).mp hrest
    obtain ⟨hne, hrn⟩ := Finset.mem_erase.mp hr
    exact (h₂ n p q r hn hp hp2 hmin hq hrn hne hdq hdr).trans (le_max_right _ _)
  · rw [← Finset.mul_prod_erase n.primeFactors f hq] at hsq
    have hdq₂ := hprime.prime.pow_dvd_of_dvd_mul_right 2 hrest hsq
    apply (le_max_left K₁ K₂).trans'
    apply h₁ n p q hn hp hp2 hmin hq hdq₂
    intro r hr hne hdr
    exact hrest ((hprime.prime.dvd_finsetProd_iff f).mpr ⟨r, Finset.mem_erase.mpr ⟨hne, hr⟩, hdr⟩)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R5_H3_R1
