import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R4

/-! Classify incoming full-order contributors by the factors supplying their prime powers. -/
namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R4_H3_R1
open Finset
open scoped Classical

-- T contains the repeated recipients of full-order factors. Outside T,
-- count the contributors whose entire prime power divides the product
-- supplied by the power of two and the simple odd components.
def H1 : Prop :=
  ∀ B : ℕ, ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let edge := fun p r : ℕ => r ∣ p ^ n.factorization p + 1 ∧
      orderOf (p : ZMod r) = 2 * n.factorization p
    let T := R.filter (fun r => ∃ p ∈ R, edge p r)
    let M := ∏ q ∈ n.primeFactors \ R, (1 + q ^ n.factorization q)
    4 ≤ S.card → T.card ≤ B → ∀ r ∈ T, B < n.factorization r →
      ((R \ T).filter (fun p => p ^ n.factorization p ∣ M ∧ edge p r)).card ≤ A

-- Count the contributors outside T inherited from a smaller shift q^d+1.
-- The exponent of the repeated source q is an odd multiple of d, at least 3d.
def H2 : Prop :=
  ∀ B : ℕ, ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let edge := fun p r : ℕ => r ∣ p ^ n.factorization p + 1 ∧
      orderOf (p : ZMod r) = 2 * n.factorization p
    let T := R.filter (fun r => ∃ p ∈ R, edge p r)
    4 ≤ S.card → T.card ≤ B → ∀ r ∈ T, B < n.factorization r →
      ((R \ T).filter (fun p => edge p r ∧ ∃ q ∈ R, ∃ d k : ℕ,
        0 < d ∧ 3 ≤ k ∧ Odd k ∧ n.factorization q = d * k ∧ p ∣ q ^ d + 1)).card ≤ C

lemma smaller_shift {p q e : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (he : 0 < e)
    (hdiv : p ∣ q ^ e + 1) (hne : orderOf (q : ZMod p) ≠ 2 * e) :
    ∃ d k : ℕ, 0 < d ∧ 3 ≤ k ∧ Odd k ∧ e = d * k ∧ p ∣ q ^ d + 1 := by
  let : Fact p.Prime := ⟨hp⟩
  let x : ZMod p := q
  have hzero := (ZMod.natCast_eq_zero_iff _ _).mpr hdiv
  push_cast at hzero
  have hx : x ^ e = -1 := eq_neg_of_add_eq_zero_left hzero
  let d := (orderOf x).gcd e
  have hd : 0 < d := Nat.gcd_pos_of_pos_right _ he
  have hdivo : d ∣ orderOf x := Nat.gcd_dvd_left _ _
  have hr : ringChar (ZMod p) ≠ 2 := by rwa [ringChar.eq (ZMod p) p]
  have horder : orderOf x / d = 2 := by
    rw [← orderOf_pow' x he.ne', hx, orderOf_neg_one, if_neg hr]
  have hdouble : 2 * d = orderOf x := by
    rw [← horder, Nat.div_mul_cancel hdivo]
  have hxd : x ^ d = -1 := (CharP.orderOf_eq_two_iff p hp2).mp (by
    rw [orderOf_pow_of_dvd hd.ne' hdivo, horder])
  obtain ⟨k, hk⟩ := Nat.gcd_dvd_right (orderOf x) e
  change e = d * k at hk
  have hodd : Odd k := (neg_one_pow_eq_neg_one_iff_odd (by
    simpa only [ne_eq, neg_one_eq_one_iff] using hr : (-1 : ZMod p) ≠ 1)).mp (by
      rwa [hk, pow_mul, hxd] at hx)
  have hk1 : k ≠ 1 := by
    rintro rfl
    simp only [mul_one] at hk
    exact hne (hk ▸ hdouble.symm)
  refine ⟨d, k, hd, ?_, hodd, hk, ?_⟩
  · obtain ⟨j, hj⟩ := hodd
    omega
  · apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    exact add_eq_zero_iff_eq_neg.mpr hxd

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R4.H3 := by
  classical
  intro h1 h2 B
  obtain ⟨A, hA⟩ := h1 B
  obtain ⟨C, hC⟩ := h2 B
  refine ⟨B + A + C, ?_⟩
  intro n hn S R four hits r hr large
  let edge := fun p r : ℕ => r ∣ p ^ n.factorization p + 1 ∧
    orderOf (p : ZMod r) = 2 * n.factorization p
  let T := R.filter (fun t => ∃ p ∈ R, edge p t)
  let U := R.filter (fun p => edge p r)
  change r ∈ R at hr
  change T.card ≤ B at hits
  change U.card ≤ _
  by_cases ht : r ∈ T
  · let f := fun q : ℕ => 1 + q ^ n.factorization q
    let M := ∏ q ∈ n.primeFactors \ R, f q
    let E := (R \ T).filter (fun p => p ^ n.factorization p ∣ M ∧ edge p r)
    let I := (R \ T).filter (fun p => edge p r ∧ ∃ q ∈ R, ∃ d k : ℕ,
      0 < d ∧ 3 ≤ k ∧ Odd k ∧ n.factorization q = d * k ∧ p ∣ q ^ d + 1)
    have hE : E.card ≤ A := hA n hn four hits r ht large
    have hI : I.card ≤ C := hC n hn four hits r ht large
    have sub : R ⊆ n.primeFactors := filter_subset _ _
    have bal : M * (∏ q ∈ R, f q) = 2 * n := by
      rw [show M = ∏ q ∈ n.primeFactors \ R, f q from rfl, prod_sdiff sub]
      have h := (OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn).2
      rwa [OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hn.2.ne'] at h
    have cover : U ⊆ (T ∪ E) ∪ I := by
      intro p hu
      obtain ⟨hpR, incoming⟩ := mem_filter.mp hu
      by_cases hpT : p ∈ T
      · exact mem_union_left _ (mem_union_left _ hpT)
      have hpRT := mem_sdiff.mpr ⟨hpR, hpT⟩
      have hp := Nat.prime_of_mem_primeFactors (sub hpR)
      by_cases hrep : p ∣ ∏ q ∈ R, f q
      · obtain ⟨q, hq, hqdiv⟩ := (Prime.dvd_finsetProd_iff hp.prime _).mp hrep
        have hqe := (Nat.prime_of_mem_primeFactors (sub hq)).factorization_pos_of_dvd
          hn.2.ne' (Nat.dvd_of_mem_primeFactors (sub hq))
        have hd : p ∣ q ^ n.factorization q + 1 := by simpa [f, add_comm] using hqdiv
        have hne : orderOf (q : ZMod p) ≠ 2 * n.factorization q :=
          fun ho => hpT (mem_filter.mpr ⟨hpR, q, hq, hd, ho⟩)
        exact mem_union_right _ (mem_filter.mpr ⟨hpRT, incoming, q, hq,
          smaller_shift hp (mem_filter.mp hpR).2.1 hqe hd hne⟩)
      · have hpow := hp.pow_dvd_iff_le_factorization hn.2.ne' |>.mpr
            (le_refl (n.factorization p))
        have htotal : p ^ n.factorization p ∣ M * ∏ q ∈ R, f q := by
          rw [bal]
          exact hpow.mul_left 2
        have hm := ((hp.coprime_iff_not_dvd.mpr hrep).pow_left (n.factorization p)
          ).dvd_of_dvd_mul_right htotal
        exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hpRT, hm, incoming⟩))
    exact (card_le_card cover).trans ((card_union_le _ _).trans
      (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add hits hE)) hI))
  · have empty : U = ∅ := eq_empty_iff_forall_notMem.mpr (by
      intro p hp
      obtain ⟨h, e⟩ := mem_filter.mp hp
      exact ht (mem_filter.mpr ⟨hr, p, h, e⟩))
    simp [empty]

end OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R4_H3_R1
