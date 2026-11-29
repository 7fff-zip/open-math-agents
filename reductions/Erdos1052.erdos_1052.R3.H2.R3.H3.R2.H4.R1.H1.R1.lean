import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R2_H4_R1

-- uses note #309161
namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R2_H4_R1_H1_R1

/-- Bound the number of divisors of twice the dyadic exponent that do not divide the exponent itself. -/
def H1 : Prop :=
  ∃ D : ℕ, ∀ n : ℕ, 0 < n →
    (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)) = 2 * n →
    (2 ^ n.factorization 2 + 1).primeFactors ⊆ n.primeFactors.erase 2 →
    ((2 * n.factorization 2).divisors \ (n.factorization 2).divisors).card ≤ D

/-- Bound the odd prime support in each admissible multiplicative order class. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, 0 < n →
    (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)) = 2 * n →
    (2 ^ n.factorization 2 + 1).primeFactors ⊆ n.primeFactors.erase 2 →
    ∀ d ∈ (2 * n.factorization 2).divisors \ (n.factorization 2).divisors,
      ((n.primeFactors.erase 2).filter (fun p => orderOf (2 : ZMod p) = d)).card ≤ B

lemma seed_order_mem {p a : ℕ} (hp : p ∈ (2 ^ a + 1).primeFactors) (hp2 : p ≠ 2) :
    orderOf (2 : ZMod p) ∈ (2 * a).divisors \ a.divisors := by
  have hzero : (2 : ZMod p) ^ a + 1 = 0 := by
    simpa using (ZMod.natCast_eq_zero_iff (2 ^ a + 1) p).mpr
      (Nat.dvd_of_mem_primeFactors hp)
  have hnot : ¬ orderOf (2 : ZMod p) ∣ a := by
    intro hd
    rw [orderOf_dvd_iff_pow_eq_one.mp hd, one_add_one_eq_two] at hzero
    have htwo : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp hzero
    exact ((Nat.dvd_prime Nat.prime_two).mp htwo).elim
      (Nat.prime_of_mem_primeFactors hp).ne_one hp2
  have ha : a ≠ 0 := by
    rintro rfl
    exact hnot (dvd_zero _)
  have hneg : (2 : ZMod p) ^ a = -1 := eq_neg_of_add_eq_zero_left hzero
  have hpow : (2 : ZMod p) ^ (2 * a) = 1 := by
    rw [Nat.mul_comm 2 a, pow_mul, hneg, neg_one_sq]
  exact Finset.mem_sdiff.mpr
    ⟨Nat.mem_divisors.mpr ⟨orderOf_dvd_iff_pow_eq_one.mpr hpow, by omega⟩,
      fun hd => hnot (Nat.dvd_of_mem_divisors hd)⟩

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R2_H4_R1.H1 := by
  rintro ⟨D, hD⟩ ⟨B, hB⟩
  refine ⟨B * D, ?_⟩
  intro n hn hbalance hseed
  let a := n.factorization 2
  let orders := (2 * a).divisors \ a.divisors
  have hmaps (p : ℕ) (hp : p ∈ (2 ^ a + 1).primeFactors) :
      orderOf (2 : ZMod p) ∈ orders :=
    seed_order_mem hp (Finset.mem_erase.mp (hseed hp)).1
  have hfibers (d : ℕ) (hd : d ∈ orders) :
      (((2 ^ a + 1).primeFactors).filter (fun p => orderOf (2 : ZMod p) = d)).card ≤ B :=
    (Finset.card_le_card (Finset.filter_subset_filter _ hseed)).trans
      (hB n hn hbalance hseed d hd)
  exact (Finset.card_le_mul_card_image_of_maps_to
      (f := fun p => orderOf (2 : ZMod p)) hmaps B hfibers).trans
    (Nat.mul_le_mul_left B (hD n hn hbalance hseed))

end OMA.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R2_H4_R1_H1_R1
