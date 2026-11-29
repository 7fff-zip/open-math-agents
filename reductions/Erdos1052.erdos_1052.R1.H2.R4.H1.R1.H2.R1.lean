import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R4_H1_R1
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

/-! If eight divides p + 1, then two is a square modulo p and minus one is a
nonsquare. Thus any component supplying p in the unitary divisor sum has odd
base q and odd exponent e. The order of -q modulo p divides e. Order one
puts p in q + 1. A larger order t puts -q among the roots of the t-th
cyclotomic polynomial, with 2t dividing p - 1. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H1_R1_H2_R1

/-- Linear factors of the odd-exponent components. -/
def H1 : Prop :=
  ∃ d : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ q ∈ n.primeFactors, q ≠ 2 → Odd (n.factorization q) →
    ∀ p ∈ (1 + q).primeFactors, p % 8 = 7 → ¬ p ^ 2 ∣ n → ¬ 2 ^ d ∣ 1 + p

/-- Higher cyclotomic factors evaluated at the negative of the odd prime. -/
def H2 : Prop :=
  ∃ d : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ q ∈ n.primeFactors, q ≠ 2 → Odd (n.factorization q) →
    ∀ t : ℕ, 1 < t → Odd t → t ∣ n.factorization q →
    ∀ p : ℕ, p.Prime → p % 8 = 7 → 2 * t ∣ p - 1 →
      (Polynomial.cyclotomic t (ZMod p)).IsRoot (-(q : ZMod p)) →
      ¬ p ^ 2 ∣ n → ¬ 2 ^ d ∣ 1 + p

private lemma exists_component {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p ∈ n.primeFactors) (hres : p % 8 = 7) :
    ∃ q ∈ n.primeFactors, q ≠ 2 ∧ Odd (n.factorization q) ∧
      (q : ZMod p) ^ n.factorization q = -1 := by
  have hprime := Nat.prime_of_mem_primeFactors hp
  let : Fact p.Prime := ⟨hprime⟩
  have hd := (Nat.dvd_of_mem_primeFactors hp).trans (dvd_mul_left n 2)
  rw [← OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn] at hd
  obtain ⟨q, hq, hdiv⟩ := (Prime.dvd_finsetProd_iff hprime.prime _).mp hd
  have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hdiv
  push_cast at hz
  have hpow : (q : ZMod p) ^ n.factorization q = -1 := by linear_combination hz
  have hns : ¬ IsSquare ((q : ZMod p) ^ n.factorization q) := by
    rw [hpow, ZMod.exists_sq_eq_neg_one_iff]
    omega
  refine ⟨q, hq, ?_, ?_, hpow⟩
  · rintro rfl
    apply hns
    exact IsSquare.pow _ ((ZMod.exists_sq_eq_two_iff (by omega : p ≠ 2)).mpr (Or.inr hres))
  · apply Nat.not_even_iff_odd.mp
    exact fun he => hns (he.isSquare_pow _)

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H1_R1.H2 := by
  rintro ⟨a, ha⟩ ⟨b, hb⟩
  let d := max 3 (max a b)
  refine ⟨d, fun n hn hsq p hp _ hs hd => ?_⟩
  have descend : ∀ k ≤ d, 2 ^ k ∣ 1 + p :=
    fun k hk => (pow_dvd_pow 2 hk).trans hd
  have h8 : 8 ∣ 1 + p := descend 3 (le_max_left ..)
  have hres : p % 8 = 7 := by omega
  have hprime := Nat.prime_of_mem_primeFactors hp
  let : Fact p.Prime := ⟨hprime⟩
  have hsimple : ¬ p ^ 2 ∣ n := by
    rw [hprime.pow_dvd_iff_le_factorization hn.2.ne', hs]
    decide
  obtain ⟨q, hq, hq2, he, hpow⟩ := exists_component hn hp hres
  let t := orderOf (-(q : ZMod p))
  have ht : t ∣ n.factorization q := by
    apply orderOf_dvd_of_pow_eq_one
    rw [he.neg_pow, hpow, neg_neg]
  by_cases ht1 : t = 1
  · have hx := orderOf_eq_one_iff.mp ht1
    have hdiv : p ∣ 1 + q := by
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      push_cast
      linear_combination -hx
    have hmem := Nat.mem_primeFactors.mpr ⟨hprime, hdiv, by positivity⟩
    exact ha n hn hsq q hq hq2 he p hmem hres hsimple
      (descend a ((le_max_left a b).trans (le_max_right ..)))
  · have hepos := (Nat.prime_of_mem_primeFactors hq).factorization_pos_of_dvd
        hn.2.ne' (Nat.dvd_of_mem_primeFactors hq)
    have htpos := Nat.pos_of_dvd_of_pos ht hepos
    have hodd := he.of_dvd_nat ht
    have hq0 : (q : ZMod p) ≠ 0 := by
      intro hz
      simp [hz, zero_pow hepos.ne'] at hpow
    have hperiod := ZMod.orderOf_dvd_card_sub_one (neg_ne_zero.mpr hq0)
    have hdouble := hodd.coprime_two_left.mul_dvd_of_dvd_of_dvd
      (show 2 ∣ p - 1 by omega) hperiod
    exact hb n hn hsq q hq hq2 he t (by omega) hodd ht p hprime hres hdouble
      ((IsPrimitiveRoot.orderOf _).isRoot_cyclotomic htpos) hsimple
      (descend b ((le_max_right a b).trans (le_max_right ..)))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H1_R1_H2_R1
