import OMAReductions.R_Erdos1052_erdos_1052_R5_H2_R1

/-! Write `q` for the largest prime divisor of a unitary perfect number.
In the product formula for the unitary divisor sum, the factor from the
power of two may account for the full multiplicity of `q`. If it falls
short, some odd prime power is minus one modulo `q`. Maximality of `q`
forces the base of that power to be smaller and its exponent to exceed one. -/

namespace OMA.R_Erdos1052_erdos_1052_R5_H2_R1_H3_R1

open OMA.R_Erdos1052_erdos_1052_R5

/-- At large binary exponents the binary component sum cannot supply the full
power of an oversized largest prime divisor. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → A < padicValNat 2 n →
    ∀ q ∈ n.primeFactors, (∀ r ∈ n.primeFactors, r ≤ q) → 2 * padicValNat 2 n < q →
      ¬ q ^ n.factorization q ∣ 1 + 2 ^ padicValNat 2 n

/-- For a smaller repeated odd base, exclude the orders modulo the largest
prime that divide twice its exponent but fail to divide the exponent. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → B < padicValNat 2 n →
    ∀ q ∈ n.primeFactors, (∀ r ∈ n.primeFactors, r ≤ q) → 2 * padicValNat 2 n < q →
    ∀ p ∈ n.primeFactors.erase 2, p < q → 2 ≤ n.factorization p →
      orderOf (p : ZMod q) ∣ 2 * n.factorization p → orderOf (p : ZMod q) ∣ n.factorization p

/-- Removing the binary factor from the product identity forces a contribution
from an odd base whenever the binary factor has insufficient multiplicity. -/
lemma odd_source {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hq : q.Prime)
    (hshort : ¬ q ^ n.factorization q ∣ 1 + 2 ^ padicValNat 2 n) :
    ∃ p ∈ n.primeFactors.erase 2, q ∣ 1 + p ^ n.factorization p := by
  have htwo : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_two, dvd_of_one_le_padicValNat (one_le_padicValNat_two hn), hn.2.ne'⟩
  have hbal := prod_eq_two_mul hn
  rw [← Finset.mul_prod_erase _ _ htwo, Nat.factorization_def n Nat.prime_two] at hbal
  have hd : q ^ n.factorization q ∣ 2 * n :=
    dvd_mul_of_dvd_right (Nat.ordProj_dvd n q) 2
  rw [← hbal] at hd
  by_contra! hnone
  apply hshort
  have hc : q.Coprime (∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p)) :=
    Nat.coprime_prod_right_iff.mpr fun p hp => hq.coprime_iff_not_dvd.mpr (hnone p hp)
  exact (hc.pow_left _).dvd_of_dvd_mul_right hd

/-- An odd source for the largest prime is smaller, has exponent at least two,
and its residue raised to that exponent is minus one modulo the largest prime. -/
lemma odd_source_order {n p q : ℕ} (hp : p ∈ n.primeFactors.erase 2)
    (hq : q.Prime) (hq2 : 2 < q) (hle : p ≤ q) (hd : q ∣ 1 + p ^ n.factorization p) :
    p < q ∧ 2 ≤ n.factorization p ∧
      orderOf (p : ZMod q) ∣ 2 * n.factorization p ∧
      ¬ orderOf (p : ZMod q) ∣ n.factorization p := by
  obtain ⟨hp2, hpm⟩ := Finset.mem_erase.mp hp
  have hpp := Nat.prime_of_mem_primeFactors hpm
  have he : 0 < n.factorization p := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp
    (by rwa [Nat.support_factorization] : p ∈ n.factorization.support))
  have hlt : p < q := by
    refine lt_of_le_of_ne hle ?_
    rintro rfl
    exact hq.not_dvd_one ((Nat.dvd_add_left (dvd_pow_self p he.ne')).mp hd)
  have htwo : 2 ∣ 1 + p ^ n.factorization p := by
    rw [add_comm, ← even_iff_two_dvd]
    exact ((hpp.odd_of_ne_two hp2).pow).add_one
  have hcop : Nat.Coprime 2 q := (Nat.coprime_primes Nat.prime_two hq).mpr (by omega)
  have hsize := Nat.le_of_dvd (by positivity : 0 < 1 + p ^ n.factorization p)
    (hcop.mul_dvd_of_dvd_of_dvd htwo hd)
  have he2 : 2 ≤ n.factorization p := by
    by_contra! h
    have : n.factorization p = 1 := by omega
    rw [this, pow_one] at hsize
    omega
  have hz : ((1 + p ^ n.factorization p : ℕ) : ZMod q) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at hz
  have hm : (p : ZMod q) ^ n.factorization p = -1 := by linear_combination hz
  refine ⟨hlt, he2, orderOf_dvd_of_pow_eq_one ?_, ?_⟩
  · rw [mul_comm, pow_mul, hm]
    norm_num
  · intro h
    have hone := orderOf_dvd_iff_pow_eq_one.mp h
    have hzero : ((2 : ℕ) : ZMod q) = 0 := by
      push_cast
      linear_combination hz - hone
    exact (by omega : ¬ q ≤ 2) (Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff _ _).mp hzero))

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R5_H2_R1.H3 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨max A B, ?_⟩
  intro n hn hab ha _ _ _ _ r hr hrd
  have hrm := Nat.mem_primeFactors.mpr ⟨hr, hrd, hn.2.ne'⟩
  let q := n.primeFactors.max' ⟨r, hrm⟩
  have hqm : q ∈ n.primeFactors := Finset.max'_mem _ _
  have hmax : ∀ t ∈ n.primeFactors, t ≤ q := fun t ht => Finset.le_max' _ t ht
  apply (hmax r hrm).trans
  by_contra! hlarge
  have hq := Nat.prime_of_mem_primeFactors hqm
  have hshort := hA n hn (lt_of_le_of_lt (le_max_left _ _) hab) q hqm hmax hlarge
  obtain ⟨p, hp, hd⟩ := odd_source hn hq hshort
  obtain ⟨hlt, he, hdbl, hmiss⟩ := odd_source_order hp hq (by omega)
    (hmax p (Finset.mem_of_mem_erase hp)) hd
  exact hmiss (hB n hn (lt_of_le_of_lt (le_max_right _ _) hab) q hqm hmax hlarge p hp hlt he hdbl)

end OMA.R_Erdos1052_erdos_1052_R5_H2_R1_H3_R1
