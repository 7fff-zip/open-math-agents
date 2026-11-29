import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R2_H2_R2

-- Step Erdos1052.erdos_1052.R2.H1.R2.H2.R1.H1.R2.H2.R2.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R2.H1.R2.H2.R1.H1.R2.H2.R2
-- Credit: @dogaozden

namespace ODStep_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R2_H2_R2_H1

open EuclideanGeometry 
open scoped BigOperators Classical

/-! Opus-D (@dogaozden): order of q mod p when p ∣ 1 + q^r. -/

private lemma od_zcast (p a : ℕ) (hd : p ∣ a) : ((a : ℕ) : ZMod p) = 0 := by
  first
  | exact (ZMod.natCast_eq_zero_iff _ p).mpr hd
  | exact (ZMod.natCast_zmod_eq_zero_iff_dvd _ p).mpr hd
  | exact (ZMod.natCast_self_eq_zero_iff_dvd _ p).mpr hd

private lemma od_zdvd (p a : ℕ) (h : ((a : ℕ) : ZMod p) = 0) : p ∣ a := by
  first
  | exact (ZMod.natCast_eq_zero_iff _ p).mp h
  | exact (ZMod.natCast_zmod_eq_zero_iff_dvd _ p).mp h

private lemma od_negone (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) : (-1 : ZMod p) ≠ 1 := by
  intro h
  have h2 : ((2 : ℕ) : ZMod p) = 0 := by push_cast; linear_combination -h
  have := (Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) Nat.prime_two).mp (od_zdvd p 2 h2)
  exact hp2 this

private lemma od_ord (p q r : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hd : p ∣ 1 + q ^ r) :
    orderOf (q : ZMod p) ≠ 0 ∧ orderOf (q : ZMod p) ∣ 2 * r ∧ ¬ orderOf (q : ZMod p) ∣ r ∧
      orderOf (q : ZMod p) ∣ p - 1 := by
  haveI := Fact.mk hp
  have hz := od_zcast p (1 + q ^ r) hd
  push_cast at hz
  have hqr : (q : ZMod p) ^ r = -1 := by linear_combination hz
  have hq2 : (q : ZMod p) ^ (2 * r) = 1 := by rw [pow_mul', hqr]; norm_num
  have hneg := od_negone p hp2
  have hr : 0 < r := by
    rcases Nat.eq_zero_or_pos r with h | h
    · rw [h, pow_zero] at hqr; exact absurd hqr.symm hneg
    · exact h
  have hq0 : (q : ZMod p) ≠ 0 := by
    intro h
    rw [h, zero_pow hr.ne'] at hqr
    exact one_ne_zero (neg_eq_zero.mp hqr.symm)
  refine ⟨?_, orderOf_dvd_of_pow_eq_one hq2, ?_, ZMod.orderOf_dvd_card_sub_one hq0⟩
  · exact (orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨2 * r, by omega, hq2⟩)).ne'
  · intro hdvd
    have h1 := orderOf_dvd_iff_pow_eq_one.mp hdvd
    rw [hqr] at h1
    exact hneg h1

private lemma od_ord_rev (p q r : ℕ) (hp : p.Prime) (h2r : orderOf (q : ZMod p) ∣ 2 * r)
    (hnr : ¬ orderOf (q : ZMod p) ∣ r) : p ∣ 1 + q ^ r := by
  haveI := Fact.mk hp
  have hsq : ((q : ZMod p) ^ r) * ((q : ZMod p) ^ r) = 1 := by
    rw [← pow_add, ← two_mul]; exact orderOf_dvd_iff_pow_eq_one.mp h2r
  rcases mul_self_eq_one_iff.mp hsq with h | h
  · exact absurd (orderOf_dvd_iff_pow_eq_one.mpr h) hnr
  · apply od_zdvd
    push_cast
    rw [h]; ring

private lemma od_v2ord (d r : ℕ) (hr : r ≠ 0) (h2 : d ∣ 2 * r) (hn : ¬ d ∣ r) :
    2 ^ (r.factorization 2 + 1) ∣ d := by
  by_contra hc
  have hd : d ≠ 0 := by
    rintro rfl
    rw [zero_dvd_iff] at h2
    omega
  have hd2 : d.factorization 2 ≤ r.factorization 2 := by
    by_contra h
    push_neg at h
    exact hc ((Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hd).mpr (by omega))
  apply hn
  rw [← Nat.factorization_le_iff_dvd hd hr]
  intro q
  by_cases hq : q = 2
  · subst hq; exact hd2
  · have h := (Nat.factorization_le_iff_dvd hd (by omega : 2 * r ≠ 0)).mpr h2 q
    rw [Nat.factorization_mul two_ne_zero hr, Finsupp.add_apply,
      Nat.Prime.factorization Nat.prime_two, Finsupp.single_apply, if_neg (Ne.symm hq),
      zero_add] at h
    exact h

private lemma od_v2p (p q r : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hd : p ∣ 1 + q ^ r) :
    2 ^ (r.factorization 2 + 1) ∣ p - 1 := by
  obtain ⟨_, h2, h3, h4⟩ := od_ord p q r hp hp2 hd
  have hr : r ≠ 0 := by rintro rfl; exact h3 (dvd_zero _)
  exact (od_v2ord _ r hr h2 h3).trans h4

private lemma od_negpow (p q r : ℕ) (hd : p ∣ 1 + q ^ r) : (q : ZMod p) ^ r = -1 := by
  have hz := od_zcast p (1 + q ^ r) hd
  push_cast at hz
  linear_combination hz

private lemma od_notdvd (p q r : ℕ) (hp : p.Prime) (hr : r ≠ 0) (hd : p ∣ 1 + q ^ r) : ¬ p ∣ q := by
  intro hpq
  have h5 : p ∣ q ^ r := dvd_pow hpq hr
  have h6 : p ∣ 1 := (Nat.dvd_add_right h5).mp (by rwa [add_comm] at hd)
  exact hp.one_lt.ne' (Nat.dvd_one.mp h6)

theorem leaf : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R2_H2_R2.H1 := by
  unfold OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R2_H2_R2.H1
  intro p q r hp hp2 hd
  rw [← Nat.factorization_def r Nat.prime_two]
  exact od_v2p p q r hp hp2 hd

end ODStep_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R2_H2_R2_H1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R2_H2_R2.H1 := ODStep_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R2_H2_R2_H1.leaf
