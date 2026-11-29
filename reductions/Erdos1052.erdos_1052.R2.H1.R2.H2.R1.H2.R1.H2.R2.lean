import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H2_R1
import Mathlib.NumberTheory.Multiplicity

/-!
# Odd target valuations in the unitary divisor equation

After removing the p-power from an active source exponent e, the remaining
valuation is exactly the Fermat valuation of the pair (q,p), independent of e.
The two exceptional mechanisms are higher exponent multiplicity and a
Wieferich congruence. Target multiplicities one and two are eliminated from
the exponent-multiplicity obstruction. The converse below proves that both
new hypotheses are necessary for the original depth bound.

The source valuation proof is adapted from @CataP97's merged reduction
Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H3.R1.H2.R1.H1.R1.H1.R1 (commit 0d753f509c). -/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H2_R1_H2_R2

theorem dvd_pow_add_one_iff {p q e : ℕ} :
    p ∣ q^e + 1 ↔ (q : ZMod p)^e = -1 := by
  rw [← ZMod.natCast_eq_zero_iff]
  simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_one, add_eq_zero_iff_eq_neg]

private theorem subtraction_lift {p x k : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (hx : 1 < x) (hd : p ∣ x-1) (hNo : ¬ p ∣ x) (hk : k ≠ 0) :
    (x^k-1).factorization p = (x-1).factorization p + k.factorization p := by
  have : Fact p.Prime := ⟨hp⟩
  simpa only [one_pow, Nat.factorization_def _ hp] using
    padicValNat.pow_sub_pow (hp.odd_of_ne_two (by omega)) hx hd hNo hk

/-- The contribution of a source (q^e+1) is its Fermat valuation
modulo powers of (p), plus the valuation of the exponent. -/
theorem source_valuation {p q e : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (hq : 1 < q) (he : e ≠ 0) (hSource : p ∣ q^e+1) :
    (q^e+1).factorization p = (q^(p-1)-1).factorization p + e.factorization p := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact (2 < p) := ⟨hp2⟩
  have hpNoTwo : ¬ p ∣ 2 := fun h => (Nat.not_le_of_gt hp2) (Nat.le_of_dvd (by decide) h)
  have hpNoSub : ¬ p ∣ p-1 := fun h =>
    (Nat.not_le_of_gt (by omega : p-1 < p)) (Nat.le_of_dvd (by omega) h)
  have hNoPow : ¬ p ∣ q^e := fun h =>
    hp.not_dvd_one ((Nat.dvd_add_right h).mp hSource)
  have hNoQ : ¬ p ∣ q := fun h => hNoPow (dvd_pow h he)
  have hqCast : (q : ZMod p) ≠ 0 := fun h =>
    hNoQ ((ZMod.natCast_eq_zero_iff q p).mp h)
  have hSign := dvd_pow_add_one_iff.mp hSource
  have hSmall : ¬ p ∣ q^e-1 := by
    intro h
    have hZero := (ZMod.natCast_eq_zero_iff (q^e-1) p).mpr h
    rw [Nat.cast_sub (Nat.one_le_pow _ _ (by omega)), Nat.cast_pow, Nat.cast_one, hSign] at hZero
    exact ZMod.neg_one_ne_one (sub_eq_zero.mp hZero)
  have hTwoFactor : (2*e).factorization p = e.factorization p := by
    rw [Nat.factorization_mul (by decide) he, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hpNoTwo, zero_add]
  have hSquared : (q^(2*e)-1).factorization p = (q^e+1).factorization p := by
    rw [Nat.mul_comm 2 e, pow_mul, ← one_pow 2, Nat.pow_two_sub_pow_two,
      Nat.factorization_mul (by omega)
        (Nat.sub_ne_zero_of_lt (one_lt_pow' hq he)),
      Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hSmall, add_zero, one_pow]
  have hDoubled : p ∣ q^(2*e)-1 := by
    rw [Nat.mul_comm 2 e, pow_mul, ← one_pow 2, Nat.pow_two_sub_pow_two]
    exact hSource.mul_right _
  have hSubDvd : p ∣ q^(p-1)-1 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    rw [Nat.cast_sub (Nat.one_le_pow _ _ (by omega)), Nat.cast_pow, Nat.cast_one,
      ZMod.pow_card_sub_one_eq_one hqCast, sub_self]
  have hLeft := subtraction_lift hp hp2 (one_lt_pow' hq (by omega : 2*e ≠ 0))
    hDoubled (fun h => hNoQ (hp.dvd_of_dvd_pow h)) (by omega : p-1 ≠ 0)
  have hRight := subtraction_lift hp hp2 (one_lt_pow' hq (by omega : p-1 ≠ 0))
    hSubDvd (fun h => hNoQ (hp.dvd_of_dvd_pow h)) (by omega : 2*e ≠ 0)
  rw [← pow_mul, hSquared, Nat.factorization_eq_zero_of_not_dvd hpNoSub, add_zero] at hLeft
  rw [← pow_mul, hTwoFactor] at hRight
  rw [Nat.mul_comm (p-1) (2*e)] at hRight
  exact hLeft.symm.trans hRight

open Finset

/-- The p-free summand at any active source equals a depth depending on the two primes alone. -/
theorem pfree_fermat {p q e : ℕ} (hp : p.Prime) (hp2 : 2 < p) (hq : 1 < q)
    (he : e ≠ 0) (hd : p ∣ 1 + q^e) :
    (1 + q^(ordCompl[p] e)).factorization p = (q^(p-1)-1).factorization p := by
  let : Fact p.Prime := ⟨hp⟩
  let m := ordCompl[p] e
  have hm : m ≠ 0 := (Nat.ordCompl_pos p he).ne'
  have hde : m * p ^ e.factorization p = e := by
    simpa only [Nat.mul_comm] using Nat.ordProj_mul_ordCompl_eq_self e p
  have hdm : p ∣ 1 + q^m := by
    rw [← ZMod.natCast_eq_zero_iff] at hd ⊢
    push_cast at hd ⊢
    have hf : ((q : ZMod p)^m)^(p^e.factorization p) = (q : ZMod p)^m := ZMod.pow_card_pow _
    rw [← hf, ← pow_mul, hde]
    exact hd
  have hf := source_valuation hp hp2 hq hm (by simpa only [add_comm] using hdm)
  rw [Nat.factorization_eq_zero_of_not_dvd (Nat.not_dvd_ordCompl hp he), add_zero] at hf
  simpa only [add_comm] using hf

/-- Actual sources can be recognized by the order modulo p. -/
theorem order_test {p q e : ℕ} (hp : p.Prime) (hp2 : 2 < p) :
    p ∣ 1 + q^e ↔ orderOf (q : ZMod p) ∣ 2*e ∧ ¬ orderOf (q : ZMod p) ∣ e := by
  let : Fact p.Prime := ⟨hp⟩
  let : Fact (2 < p) := ⟨hp2⟩
  rw [add_comm, dvd_pow_add_one_iff, orderOf_dvd_iff_pow_eq_one, orderOf_dvd_iff_pow_eq_one,
    Nat.mul_comm 2 e, pow_mul]
  constructor
  · intro h
    rw [h]
    exact ⟨by norm_num, ZMod.neg_one_ne_one⟩
  · rintro ⟨ht, hn⟩
    exact (eq_or_eq_neg_of_sq_eq_sq _ _ (ht.trans (one_pow 2).symm)).resolve_left hn

/-- Only exponents divisible by p² can exceed depth one. Such an edge must
start at a repeated prime component and end at a component divisible by p³. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    ∀ p : ℕ, p.Prime → p ≠ 2 → p^3 ∣ n → ∀ q ∈ n.primeFactors, q ≠ p →
      p^2 ∣ n.factorization q → p ∣ 1 + q^n.factorization q → (n.factorization q).factorization p ≤ A

/-- Bound Fermat depth on repeated targets passing both tests: the base is
Wieferich modulo p² and the multiplicative order allows an active source. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    ∀ p : ℕ, p.Prime → p ≠ 2 → p^2 ∣ n → ∀ q ∈ n.primeFactors, q ≠ p →
      orderOf (q : ZMod p) ∣ 2*n.factorization q → ¬ orderOf (q : ZMod p) ∣ n.factorization q →
      p^2 ∣ q^(p-1)-1 → (q^(p-1)-1).factorization p ≤ B

private theorem source_le_target {p q n : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hn : Erdos1052.IsUnitaryPerfect n) (hq : q ∈ n.primeFactors) :
    (q^n.factorization q+1).factorization p ≤ n.factorization p := by
  obtain ⟨hnpos, hprod⟩ := OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn
  rw [OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hnpos.ne'] at hprod
  have hd : 1+q^n.factorization q ∣ 2*n := hprod ▸
    Finset.dvd_prod_of_mem (fun r => 1+r^n.factorization r) hq
  have hval := (Nat.factorization_le_iff_dvd (by positivity) (by positivity)).2 hd p
  have hnot : ¬ p ∣ 2 := fun h => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
  rw [Nat.factorization_mul (by decide) hnpos.ne', Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hnot] at hval
  simpa only [add_comm, zero_add] using hval

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H2_R1.H2 := by
  rintro ⟨A,hA⟩ ⟨B,hB⟩
  refine ⟨max 1 (max A B), ?_⟩
  intro n hn h4 p hp hp2 q hq hqp hsource
  have hgt : 2 < p := by have := hp.two_le; omega
  have hqprime := Nat.prime_of_mem_primeFactors hq
  have hn0 := (OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn).1.ne'
  have he : n.factorization q ≠ 0 := (hqprime.factorization_pos_of_dvd hn0
    (Nat.dvd_of_mem_primeFactors hq)).ne'
  have hfermat := pfree_fermat hp hgt hqprime.one_lt he hsource
  rw [hfermat]
  have hz : q^(p-1)-1 ≠ 0 :=
    Nat.sub_ne_zero_of_lt (one_lt_pow' hqprime.one_lt (by omega))
  have hvpos : 0 < (q^(p-1)-1).factorization p := by
    rw [← hfermat]
    let : Fact p.Prime := ⟨hp⟩
    apply hp.factorization_pos_of_dvd (by positivity)
    rw [← ZMod.natCast_eq_zero_iff] at hsource ⊢
    push_cast at hsource ⊢
    have hf := ZMod.pow_card_pow ((q : ZMod p)^(ordCompl[p] (n.factorization q)))
      (n := (n.factorization q).factorization p)
    rw [← hf, ← pow_mul, Nat.mul_comm _ (p ^ _), Nat.ordProj_mul_ordCompl_eq_self]
    exact hsource
  have total := source_valuation hp hgt hqprime.one_lt he (by simpa only [add_comm] using hsource)
  have budget := source_le_target hp hp2 hn hq
  constructor
  · by_cases hsmall : (n.factorization q).factorization p ≤ 1
    · omega
    have hram := (hp.pow_dvd_iff_le_factorization he).2 (by omega : 2 ≤ (n.factorization q).factorization p)
    have hcube := (hp.pow_dvd_iff_le_factorization hn0).2 (by omega : 3 ≤ n.factorization p)
    have := hA n hn h4 p hp hp2 hcube q hq hqp hram hsource
    omega
  · by_cases hsmall : (q^(p-1)-1).factorization p ≤ 1
    · omega
    obtain ⟨horder, hexcl⟩ := (order_test hp hgt).1 hsource
    have hsq := (hp.pow_dvd_iff_le_factorization hn0).2 (by omega : 2 ≤ n.factorization p)
    have hwie := (hp.pow_dvd_iff_le_factorization hz).2 (by omega : 2 ≤ (q^(p-1)-1).factorization p)
    have := hB n hn h4 p hp hp2 hsq q hq hqp horder hexcl hwie
    omega

/-- Both exceptional-case bounds inherit the original uniform constant. -/
theorem necessary (h : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H2_R1.H2) : H1 ∧ H2 := by
  obtain ⟨D, hD⟩ := h
  constructor
  · refine ⟨D, ?_⟩
    intro n hn h4 p hp hp2 _ q hq hqp _ hd
    exact (hD n hn h4 p hp hp2 q hq hqp hd).1
  · refine ⟨D, ?_⟩
    intro n hn h4 p hp hp2 _ q hq hqp horder hexcl _
    have hgt : 2 < p := by have := hp.two_le; omega
    have hd := (order_test hp hgt).2 ⟨horder,hexcl⟩
    have hqprime := Nat.prime_of_mem_primeFactors hq
    have hn0 := (OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn).1.ne'
    have he := (hqprime.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hq)).ne'
    rw [← pfree_fermat hp hgt hqprime.one_lt he hd]
    exact (hD n hn h4 p hp hp2 q hq hqp hd).2

end OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H2_R1_H2_R2
