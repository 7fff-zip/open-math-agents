import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R4

/-! An odd prime dividing r ^ e + 1 gives a multiplicative order d dividing 2e
but not e. The complementary divisor 2e / d is then an odd divisor of e.
This bounds the number of possible orders and leaves a primitive divisor count
for each order. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R4_H1_R1

/-- Bound the number of odd divisors of a prime exponent in the specified family. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ 2 ≤ n.factorization p) →
    ∀ r ∈ n.primeFactors, ((n.factorization r).divisors.filter Odd).card ≤ A

/-- Bound the number of primitive prime divisors of a single term of the sequence
    r ^ d - 1 at the indices relevant to the component r ^ e. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ 2 ≤ n.factorization p) →
    ∀ r ∈ n.primeFactors, ∀ d : ℕ, d ∣ 2 * n.factorization r → ¬ d ∣ n.factorization r →
      ((r ^ d - 1).primeFactors.filter fun q => orderOf (r : ZMod q) = d).card ≤ B

/-- Taking complementary divisors sends the possible orders injectively to odd divisors of e. -/
lemma card_orders_le {e : ℕ} (he : 0 < e) :
    ((2 * e).divisors \ e.divisors).card ≤ (e.divisors.filter Odd).card := by
  have hpos : 0 < 2 * e := by omega
  apply Finset.card_le_card_of_injOn (fun d => 2 * e / d)
  · intro d hd
    obtain ⟨hmem, hnot⟩ := Finset.mem_sdiff.mp hd
    have hdvd := Nat.dvd_of_mem_divisors hmem
    have hmul := Nat.div_mul_cancel hdvd
    have hodd : Odd (2 * e / d) := by
      by_contra ho
      obtain ⟨k, hk⟩ := Nat.not_odd_iff_even.mp ho
      apply hnot (Nat.mem_divisors.mpr ⟨⟨k, ?_⟩, he.ne'⟩)
      rw [hk, add_mul] at hmul
      nlinarith only [hmul]
    exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr
      ⟨hodd.coprime_two_right.dvd_of_dvd_mul_left (Nat.div_dvd_of_dvd hdvd), he.ne'⟩, hodd⟩
  · intro a ha b hb hab
    have hinv (d : ℕ) (hd : d ∈ (2 * e).divisors \ e.divisors) :
        2 * e / (2 * e / d) = d :=
      Nat.div_div_self (Nat.dvd_of_mem_divisors (Finset.mem_sdiff.mp hd).1) hpos.ne'
    exact (hinv a ha).symm.trans ((congrArg (fun k => 2 * e / k) hab).trans (hinv b hb))

lemma order_of_odd_divisor {r e q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (hd : q ∣ 1 + r ^ e) :
    orderOf (r : ZMod q) ∣ 2 * e ∧ ¬ orderOf (r : ZMod q) ∣ e := by
  have hzero : 1 + (r : ZMod q) ^ e = 0 := by
    simpa using (ZMod.natCast_eq_zero_iff _ _).mpr hd
  have hneg : (r : ZMod q) ^ e = -1 := by linear_combination hzero
  constructor
  · apply orderOf_dvd_of_pow_eq_one
    rw [two_mul, pow_add, hneg]
    simp
  · intro h
    have hone := orderOf_dvd_iff_pow_eq_one.mp h
    have htwo : ((2 : ℕ) : ZMod q) = 0 := by
      push_cast
      linear_combination hzero - hone
    exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp
      ((ZMod.natCast_eq_zero_iff _ _).mp htwo))

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R4.H1 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨A * B, ?_⟩
  intro n hn hrep r hr
  let e := n.factorization r
  let D := (2 * e).divisors \ e.divisors
  let P := fun d : ℕ => (r ^ d - 1).primeFactors.filter fun q => orderOf (r : ZMod q) = d
  have hrp := Nat.prime_of_mem_primeFactors hr
  have he : 0 < e := hrp.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hr)
  have cover : ((n.primeFactors.erase 2).filter fun q => q ∣ 1 + r ^ e) ⊆ D.biUnion P := by
    intro q hq
    obtain ⟨hm, hd⟩ := Finset.mem_filter.mp hq
    obtain ⟨hq2, hqn⟩ := Finset.mem_erase.mp hm
    have hqp := Nat.prime_of_mem_primeFactors hqn
    let d := orderOf (r : ZMod q)
    obtain ⟨hdiv, hnot⟩ := order_of_odd_divisor hqp hq2 hd
    have hdmem : d ∈ D := Finset.mem_sdiff.mpr
      ⟨Nat.mem_divisors.mpr ⟨hdiv, by omega⟩, fun h => hnot (Nat.dvd_of_mem_divisors h)⟩
    have hdpos := Nat.pos_of_mem_divisors (Finset.mem_sdiff.mp hdmem).1
    have hpow : 1 < r ^ d := one_lt_pow₀ hrp.one_lt hdpos.ne'
    have hqd : q ∣ r ^ d - 1 := by
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      rw [Nat.cast_sub hpow.le, Nat.cast_pow, Nat.cast_one, pow_orderOf_eq_one, sub_self]
    exact Finset.mem_biUnion.mpr ⟨d, hdmem, Finset.mem_filter.mpr
      ⟨Nat.mem_primeFactors.mpr ⟨hqp, hqd, by omega⟩, rfl⟩⟩
  calc
    _ ≤ (D.biUnion P).card := Finset.card_le_card cover
    _ ≤ D.card * B := D.card_biUnion_le_card_mul P B (by
      intro d hd
      obtain ⟨hm, hnot⟩ := Finset.mem_sdiff.mp hd
      exact hB n hn hrep r hr d (Nat.dvd_of_mem_divisors hm)
        (fun h => hnot (Nat.mem_divisors.mpr ⟨h, he.ne'⟩)))
    _ ≤ A * B := Nat.mul_le_mul_right B ((card_orders_le he).trans (hA n hn hrep r hr))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R4_H1_R1
