import OMAStatements.S_mo_150492
import Mathlib

namespace MO150492

open MvPowerSeries Finset Classical

/-- the geometric series of a monomial -/
noncomputable def geom (v : Fin 2 →₀ ℕ) : MvPowerSeries (Fin 2) ℚ :=
  fun w => if ∃ c : ℕ, w = c • v then 1 else 0

lemma coeff_geom (v w : Fin 2 →₀ ℕ) :
    coeff w (geom v) = if ∃ c : ℕ, w = c • v then 1 else 0 := rfl

lemma geom_eq (v : Fin 2 →₀ ℕ) (hv : v ≠ 0) :
    (1 - monomial v (1 : ℚ))⁻¹ = geom v := by
  symm
  rw [MvPowerSeries.eq_inv_iff_mul_eq_one]
  · ext w
    rw [mul_sub, mul_one, map_sub, coeff_mul_monomial, coeff_one, coeff_geom]
    by_cases hw : w = 0
    · subst hw
      have : ¬ v ≤ 0 := fun h => hv (nonpos_iff_eq_zero.1 h)
      rw [if_neg this, if_pos ⟨0, by simp⟩]; simp
    · simp only [hw, if_false, mul_one]
      by_cases hvw : v ≤ w
      · rw [if_pos hvw, coeff_geom]
        have : (∃ c : ℕ, w = c • v) ↔ (∃ c : ℕ, w - v = c • v) := by
          constructor
          · rintro ⟨c, hc⟩
            cases c with
            | zero => exact absurd (by simpa using hc) hw
            | succ c => exact ⟨c, by rw [hc, succ_nsmul, add_tsub_cancel_right]⟩
          · rintro ⟨c, hc⟩
            exact ⟨c + 1, by rw [succ_nsmul, ← hc, tsub_add_cancel_of_le hvw]⟩
        by_cases h : ∃ c : ℕ, w = c • v
        · rw [if_pos h, if_pos (this.1 h)]; simp
        · rw [if_neg h, if_neg (fun h' => h (this.2 h'))]; simp
      · rw [if_neg hvw, sub_zero]
        rw [if_neg]
        rintro ⟨c, hc⟩
        cases c with
        | zero => exact hw (by simpa using hc)
        | succ c => exact hvw (by rw [hc, succ_nsmul]; exact le_add_self)
  · rw [← coeff_zero_eq_constantCoeff_apply, map_sub, coeff_monomial, if_neg (Ne.symm hv)]; simp

/-- index set -/
abbrev Idx := Σ _ : ℕ, ℕ

def S (t : ℕ) : Finset Idx := (Finset.Icc 1 t).sigma (fun i => Finset.range (i + 1))

noncomputable def vec (s : Idx) : Fin 2 →₀ ℕ := Finsupp.single 0 s.1 + Finsupp.single 1 s.2

@[simp] lemma vec0 (s : Idx) : vec s 0 = s.1 := by simp [vec]
@[simp] lemma vec1 (s : Idx) : vec s 1 = s.2 := by simp [vec]

lemma mem_S {t : ℕ} {s : Idx} : s ∈ S t ↔ 1 ≤ s.1 ∧ s.1 ≤ t ∧ s.2 ≤ s.1 := by
  simp [S, and_assoc]

lemma genFun_eq (t : ℕ) : OMA.S_mo_150492.genFun t = ∏ s ∈ S t, geom (vec s) := by
  unfold OMA.S_mo_150492.genFun S
  rw [Finset.prod_sigma']
  apply Finset.prod_congr rfl
  intro s hs
  have hi1 : 1 ≤ s.1 := (mem_S.1 hs).1
  rw [← geom_eq]
  · rw [X_pow_eq, X_pow_eq, monomial_mul_monomial, one_mul]; rfl
  · intro h
    have := congrArg (fun f => f 0) h
    simp at this
    omega

lemma coeff_genFun (t : ℕ) (d : Fin 2 →₀ ℕ) :
    coeff d (OMA.S_mo_150492.genFun t) =
      (((finsuppAntidiag (S t) d).filter
        (fun l => ∀ s ∈ S t, ∃ c : ℕ, l s = c • vec s)).card : ℚ) := by
  rw [genFun_eq, coeff_prod]
  simp_rw [coeff_geom]
  rw [Finset.sum_congr rfl (fun l _ => Finset.prod_boole), Finset.sum_boole]

section comb

variable {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
include hp hq hpq

lemma pq_inj {a b a' b' : ℕ} (h : p ^ a * q ^ b = p ^ a' * q ^ b') : a = a' ∧ b = b' := by
  have hp0 : p ≠ 0 := hp.ne_zero
  have hq0 : q ≠ 0 := hq.ne_zero
  have key : ∀ x y : ℕ, (p ^ x * q ^ y).factorization p = x ∧
      (p ^ x * q ^ y).factorization q = y := by
    intro x y
    have e1 : q.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd
      (fun h => hpq ((Nat.prime_dvd_prime_iff_eq hp hq).1 h))
    have e2 : p.factorization q = 0 := Nat.factorization_eq_zero_of_not_dvd
      (fun h => hpq ((Nat.prime_dvd_prime_iff_eq hq hp).1 h).symm)
    rw [Nat.factorization_mul (pow_ne_zero _ hp0) (pow_ne_zero _ hq0)]
    simp [Nat.factorization_pow, hp.factorization_self, hq.factorization_self, e1, e2]
  have h1 := key a b
  have h2 := key a' b'
  rw [h] at h1
  exact ⟨h1.1.symm.trans h2.1, h1.2.symm.trans h2.2⟩

end comb

/-- the divisor attached to an index -/
def e (p q : ℕ) (s : Idx) : ℕ := p ^ (s.1 - s.2) * q ^ s.2

noncomputable def Φ (p q t : ℕ) (l : Idx →₀ (Fin 2 →₀ ℕ)) : Multiset ℕ :=
  ∑ s ∈ S t, Multiset.replicate (l s 0 / s.1) (e p q s)

noncomputable def A (t : ℕ) (d : Fin 2 →₀ ℕ) : Finset (Idx →₀ (Fin 2 →₀ ℕ)) :=
  (finsuppAntidiag (S t) d).filter (fun l => ∀ s ∈ S t, ∃ c : ℕ, l s = c • vec s)

lemma prod_Φ (p q t : ℕ) (l : Idx →₀ (Fin 2 →₀ ℕ)) : (Φ p q t l).prod =
    p ^ (∑ s ∈ S t, (l s 0 / s.1) * (s.1 - s.2)) * q ^ (∑ s ∈ S t, (l s 0 / s.1) * s.2) := by
  unfold Φ
  rw [Multiset.prod_sum]
  simp_rw [Multiset.prod_replicate]
  rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro s _
  simp only [e]
  rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm (s.1 - s.2), mul_comm s.2]

lemma A_val {t : ℕ} {d : Fin 2 →₀ ℕ} {l : Idx →₀ (Fin 2 →₀ ℕ)} (hl : l ∈ A t d) {s : Idx}
    (hs : s ∈ S t) : l s = (l s 0 / s.1) • vec s := by
  obtain ⟨c, hc⟩ := (Finset.mem_filter.1 hl).2 s hs
  have h1 : 1 ≤ s.1 := (mem_S.1 hs).1
  have : l s 0 / s.1 = c := by
    rw [hc]; simp only [Finsupp.smul_apply, vec0, smul_eq_mul]
    exact Nat.mul_div_cancel c (by omega)
  rw [this, hc]

lemma sum_eval {t n k : ℕ} {l : Idx →₀ (Fin 2 →₀ ℕ)}
    (hl : l ∈ A t (Finsupp.single 0 n + Finsupp.single 1 k)) :
    ∑ s ∈ S t, (l s 0 / s.1) * s.1 = n ∧ ∑ s ∈ S t, (l s 0 / s.1) * s.2 = k := by
  have h := (mem_finsuppAntidiag.1 (Finset.mem_filter.1 hl).1).1
  have h0 := congrArg (fun f => f 0) h
  have h1 := congrArg (fun f => f 1) h
  simp only [Finsupp.finsetSum_apply] at h0 h1
  rw [Finset.sum_congr rfl (fun s hs => by rw [A_val hl hs])] at h0 h1
  simp at h0 h1
  exact ⟨h0, h1⟩

section comb2

variable {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
include hp hq hpq

lemma e_inj {t : ℕ} {s s' : Idx} (hs : s ∈ S t) (hs' : s' ∈ S t) (h : e p q s = e p q s') :
    s = s' := by
  obtain ⟨h1, h2⟩ := pq_inj hp hq hpq h
  have := (mem_S.1 hs).2.2
  have := (mem_S.1 hs').2.2
  obtain ⟨a, b⟩ := s
  obtain ⟨a', b'⟩ := s'
  simp only at *
  have : a = a' := by omega
  subst this
  subst h2
  rfl

lemma count_Φ {t : ℕ} (l : Idx →₀ (Fin 2 →₀ ℕ)) {s : Idx} (hs : s ∈ S t) :
    (Φ p q t l).count (e p q s) = l s 0 / s.1 := by
  unfold Φ
  rw [Multiset.count_sum', Finset.sum_eq_single s]
  · simp
  · intro s' hs' hne
    rw [Multiset.count_replicate, if_neg]
    intro h
    exact hne (e_inj hp hq hpq hs' hs h)
  · intro h
    exact absurd hs h

lemma e_ge_two {t : ℕ} {s : Idx} (hs : s ∈ S t) : 2 ≤ e p q s := by
  have h1 := (mem_S.1 hs).1
  have h3 := (mem_S.1 hs).2.2
  have hne0 : e p q s ≠ 0 := by
    unfold e; exact mul_ne_zero (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ hq.ne_zero)
  have hne1 : e p q s ≠ 1 := by
    intro h
    have : p ^ (s.1 - s.2) * q ^ s.2 = p ^ 0 * q ^ 0 := by simpa [e] using h
    obtain ⟨h4, h5⟩ := pq_inj hp hq hpq this
    omega
  omega

end comb2

theorem final : type_of% @OMA.S_mo_150492.main := by
  intro p q hp hq hpq t n k hkn hnt
  rw [coeff_genFun]
  unfold OMA.S_mo_150492.numFactorizations
  have hF : {s : Multiset ℕ | (∀ d ∈ s, 2 ≤ d) ∧ s.prod = p ^ (n - k) * q ^ k} =
      ((A t (Finsupp.single 0 n + Finsupp.single 1 k)).image (Φ p q t) :
        Set (Multiset ℕ)) := by
    ext m
    simp only [Set.mem_ofPred_eq, Finset.coe_image, Set.mem_image, Finset.mem_coe]
    constructor
    · rintro ⟨h2, hprod⟩
      have hel : ∀ x ∈ m, ∃ s ∈ S t, x = e p q s := by
        intro x hx
        have hdvd : x ∣ p ^ (n - k) * q ^ k := hprod ▸ Multiset.dvd_prod hx
        obtain ⟨y, z, hy, hz, hyz⟩ := Nat.dvd_mul.1 hdvd
        obtain ⟨a, ha, rfl⟩ := (Nat.dvd_prime_pow hp).1 hy
        obtain ⟨b, hb, rfl⟩ := (Nat.dvd_prime_pow hq).1 hz
        refine ⟨⟨a + b, b⟩, ?_, ?_⟩
        · rw [mem_S]
          refine ⟨?_, by simp only; omega, by simp only; omega⟩
          by_contra h0
          have ha0 : a = 0 := by simp only at h0; omega
          have hb0 : b = 0 := by simp only at h0; omega
          subst ha0 hb0
          have := h2 x hx
          rw [← hyz] at this
          simp at this
        · simp only [e, Nat.add_sub_cancel]
          exact hyz.symm
      set l : Idx →₀ (Fin 2 →₀ ℕ) :=
        ∑ s ∈ S t, Finsupp.single s ((m.count (e p q s)) • vec s) with hl
      have lapp : ∀ s ∈ S t, l s = (m.count (e p q s)) • vec s := by
        intro s hs
        rw [hl, Finsupp.finsetSum_apply, Finset.sum_eq_single s]
        · simp
        · intro s' _ hne
          simp [hne]
        · intro h
          exact absurd hs h
      have lzero : ∀ s ∉ S t, l s = 0 := by
        intro s hs
        rw [hl, Finsupp.finsetSum_apply]
        apply Finset.sum_eq_zero
        intro s' hs'
        have : s' ≠ s := fun h => hs (h ▸ hs')
        simp [this]
      have lc : ∀ s ∈ S t, l s 0 / s.1 = m.count (e p q s) := by
        intro s hs
        rw [lapp s hs]
        have h1 : 1 ≤ s.1 := (mem_S.1 hs).1
        simp only [Finsupp.smul_apply, vec0, smul_eq_mul]
        exact Nat.mul_div_cancel _ (by omega)
      have hm : Φ p q t l = m := by
        ext x
        by_cases hx : ∃ s ∈ S t, x = e p q s
        · obtain ⟨s, hs, rfl⟩ := hx
          rw [count_Φ hp hq hpq l hs, lc s hs]
        · have : x ∉ m := fun h => hx (hel x h)
          rw [Multiset.count_eq_zero.2 this]
          unfold Φ
          rw [Multiset.count_sum']
          apply Finset.sum_eq_zero
          intro s hs
          rw [Multiset.count_replicate, if_neg]
          intro h
          exact hx ⟨s, hs, h.symm⟩
      refine ⟨l, ?_, hm⟩
      have hsum := prod_Φ p q t l
      rw [hm, hprod] at hsum
      obtain ⟨hs1, hs2⟩ := pq_inj hp hq hpq hsum
      rw [Finset.sum_congr rfl (fun s hs => by rw [lc s hs])] at hs1 hs2
      have key : ∑ s ∈ S t, m.count (e p q s) * s.1 = n := by
        rw [Finset.sum_congr rfl (fun s hs => by
          rw [show s.1 = (s.1 - s.2) + s.2 from (Nat.sub_add_cancel (mem_S.1 hs).2.2).symm,
            mul_add]), Finset.sum_add_distrib]
        omega
      unfold A
      rw [Finset.mem_filter, mem_finsuppAntidiag]
      refine ⟨⟨?_, ?_⟩, fun s hs => ⟨_, lapp s hs⟩⟩
      · ext i
        rw [Finsupp.finsetSum_apply, Finset.sum_congr rfl (fun s hs => by rw [lapp s hs])]
        fin_cases i
        · simpa using key
        · simpa using hs2.symm
      · intro s hs
        by_contra h
        exact (Finsupp.mem_support_iff.1 hs) (lzero s h)
    · rintro ⟨l, hl, rfl⟩
      refine ⟨?_, ?_⟩
      · intro x hx
        unfold Φ at hx
        obtain ⟨s, hs, hx'⟩ := Multiset.mem_sum.1 hx
        rw [Multiset.eq_of_mem_replicate hx']
        exact e_ge_two hp hq hpq hs
      · rw [prod_Φ]
        obtain ⟨h1, h2⟩ := sum_eval hl
        rw [Finset.sum_congr rfl (fun s hs => show (l s 0 / s.1) * s.1 =
          (l s 0 / s.1) * (s.1 - s.2) + (l s 0 / s.1) * s.2 by
            rw [← mul_add, Nat.sub_add_cancel (mem_S.1 hs).2.2]), Finset.sum_add_distrib] at h1
        rw [h2]
        congr 2
        omega
  rw [hF, Set.ncard_coe_finset, Finset.card_image_of_injOn]
  · rfl
  intro l hl l' hl' h
  ext s : 1
  by_cases hs : s ∈ S t
  · rw [A_val hl hs, A_val hl' hs, ← count_Φ hp hq hpq l hs, ← count_Φ hp hq hpq l' hs]
    rw [h]
  · have s1 := (mem_finsuppAntidiag.1 (Finset.mem_filter.1 hl).1).2
    have s2 := (mem_finsuppAntidiag.1 (Finset.mem_filter.1 hl').1).2
    rw [Finsupp.notMem_support_iff.1 (fun h => hs (s1 h)),
      Finsupp.notMem_support_iff.1 (fun h => hs (s2 h))]

end MO150492

theorem OMA.solution : type_of% @OMA.S_mo_150492.main := MO150492.final
