import OMAStatements.S_mo_365830
import Mathlib

namespace MO365830
open Polynomial

lemma binom (p : ℕ) (hp : p.Prime) {A : Type*} [CommRing A] (a b : A) :
    (p : A) * ∑ i ∈ Finset.Ioo 0 p, ((p.choose i / p : ℕ) : A) * a ^ i * b ^ (p - i)
      = (a + b) ^ p - a ^ p - b ^ p := by
  rw [Finset.mul_sum]
  have h1 : ∀ i ∈ Finset.Ioo 0 p, (p : A) * (((p.choose i / p : ℕ) : A) * a ^ i * b ^ (p - i))
      = a ^ i * b ^ (p - i) * (p.choose i : A) := by
    intro i hi
    rw [Finset.mem_Ioo] at hi
    have hd : p ∣ p.choose i := hp.dvd_choose_self hi.1.ne' hi.2
    have : (p : A) * ((p.choose i / p : ℕ) : A) = (p.choose i : A) := by
      rw [← Nat.cast_mul, Nat.mul_div_cancel' hd]
    rw [← mul_assoc, ← mul_assoc, this]; ring
  rw [Finset.sum_congr rfl h1, add_pow, Finset.sum_range_succ, Finset.range_eq_Ico,
    Finset.sum_eq_sum_Ico_succ_bot hp.pos, ← Finset.Ico_succ_left_eq_Ioo]
  simp

variable (p : ℕ) [hp : Fact p.Prime]

noncomputable def phi : ℤ[X] →+* ℤ[X] := eval₂RingHom C (X ^ p + (p : ℤ[X]) * X)

lemma phi_X : phi p X = X ^ p + (p : ℤ[X]) * X := by simp [phi]

lemma map_phi : (Polynomial.mapRingHom (Int.castRingHom (ZMod p))).comp (phi p) =
    (expand (ZMod p) p : (ZMod p)[X] →+* (ZMod p)[X]).comp
      (Polynomial.mapRingHom (Int.castRingHom (ZMod p))) := by
  apply Polynomial.ringHom_ext
  · intro a; simp [phi]
  · simp [phi_X]

lemma dvd_phi (f : ℤ[X]) : (p : ℤ[X]) ∣ phi p f - f ^ p := by
  rw [← map_natCast C, C_dvd_iff_dvd_coeff]
  intro i
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  have h : (Polynomial.map (Int.castRingHom (ZMod p)) (phi p f - f ^ p)) = 0 := by
    rw [Polynomial.map_sub, Polynomial.map_pow]
    have := congrArg (fun g => g f) (map_phi p)
    simp only [RingHom.coe_comp, Function.comp_apply, coe_mapRingHom] at this
    rw [this]
    simp [ZMod.expand_card]
  have := congrArg (fun g => g.coeff i) h
  simp only [Polynomial.coeff_map, Polynomial.coeff_zero] at this
  simpa using this

noncomputable def dA (f : ℤ[X]) : ℤ[X] := Classical.choose (dvd_phi p f)

lemma dA_spec (f : ℤ[X]) : phi p f - f ^ p = (p : ℤ[X]) * dA p f :=
  Classical.choose_spec (dvd_phi p f)

lemma cancel {a b : ℤ[X]} (h : (p : ℤ[X]) * a = p * b) : a = b :=
  mul_left_cancel₀ (Nat.cast_ne_zero.mpr hp.out.ne_zero) h

lemma dA_zero : dA p 0 = 0 := by
  apply cancel p; rw [← dA_spec]; simp [hp.out.ne_zero]

lemma dA_one : dA p 1 = 0 := by
  apply cancel p; rw [← dA_spec]; simp

lemma dA_X : dA p X = X := by
  apply cancel p; rw [← dA_spec, phi_X]; ring

lemma dA_mul (a b : ℤ[X]) : dA p (a * b) = a ^ p * dA p b + b ^ p * dA p a + p * dA p a * dA p b := by
  apply cancel p
  have ha := dA_spec p a
  have hb := dA_spec p b
  have hab := dA_spec p (a * b)
  rw [map_mul] at hab
  linear_combination (-1 : ℤ[X]) * hab + phi p b * ha + (a ^ p + p * dA p a) * hb

lemma dA_add (a b : ℤ[X]) : dA p (a + b) = dA p a + dA p b -
    ∑ i ∈ Finset.Ioo 0 p, ((p.choose i / p : ℕ) : ℤ[X]) * a ^ i * b ^ (p - i) := by
  apply cancel p
  have ha := dA_spec p a
  have hb := dA_spec p b
  have hab := dA_spec p (a + b)
  rw [map_add] at hab
  have hbin := binom p hp.out a b
  linear_combination (-1 : ℤ[X]) * hab + ha + hb + hbin


open OMA.S_mo_365830

lemma Xp_mem : (X ^ p : ℤ[X]) ∈ I p := Ideal.subset_span (by simp)

lemma pX_mem : ((p : ℤ[X]) * X) ∈ I p := by
  have : (C (p : ℤ) * X : ℤ[X]) ∈ I p := Ideal.subset_span (by simp)
  simpa using this

lemma sum_mem_of_right (a i : ℤ[X]) (hi : i ∈ I p) :
    ∑ j ∈ Finset.Ioo 0 p, ((p.choose j / p : ℕ) : ℤ[X]) * a ^ j * i ^ (p - j) ∈ I p := by
  apply Ideal.sum_mem
  intro j hj
  rw [Finset.mem_Ioo] at hj
  apply Ideal.mul_mem_left
  exact Ideal.pow_mem_of_mem _ hi _ (by omega)

lemma sum_mem_of_left (i b : ℤ[X]) (hi : i ∈ I p) :
    ∑ j ∈ Finset.Ioo 0 p, ((p.choose j / p : ℕ) : ℤ[X]) * i ^ j * b ^ (p - j) ∈ I p := by
  apply Ideal.sum_mem
  intro j hj
  rw [Finset.mem_Ioo] at hj
  apply Ideal.mul_mem_right
  apply Ideal.mul_mem_left
  exact Ideal.pow_mem_of_mem _ hi _ hj.1

lemma dA_Xpow (k : ℕ) (hk : 1 ≤ k) : dA p (X ^ (k + 1)) ∈ I p := by
  rw [pow_succ, dA_mul, dA_X]
  refine Ideal.add_mem _ (Ideal.add_mem _ ?_ ?_) ?_
  · apply Ideal.mul_mem_right
    rw [← pow_mul]
    obtain ⟨m, hm⟩ : ∃ m, k * p = p + m := ⟨(k - 1) * p, by
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      simp [add_mul, add_comm]⟩
    rw [hm, pow_add]
    exact Ideal.mul_mem_right _ _ (Xp_mem p)
  · exact Ideal.mul_mem_right _ _ (Xp_mem p)
  · have : (p : ℤ[X]) * dA p (X ^ k) * X = dA p (X ^ k) * ((p : ℤ[X]) * X) := by ring
    rw [this]
    exact Ideal.mul_mem_left _ _ (pX_mem p)

lemma dA_mem (f : ℤ[X]) (hf : f ∈ I p) : dA p f ∈ I p := by
  induction hf using Submodule.span_induction with
  | mem x hx =>
    rcases hx with rfl | hx
    · rw [dA_mul, dA_X]
      refine Ideal.add_mem _ (Ideal.add_mem _ ?_ ?_) ?_
      · have hp1 : p = (p - 1) + 1 := by have := hp.out.pos; omega
        rw [hp1, pow_succ, mul_assoc, ← hp1]
        apply Ideal.mul_mem_left
        simpa using pX_mem p
      · exact Ideal.mul_mem_right _ _ (Xp_mem p)
      · have : (p : ℤ[X]) * dA p (C (p : ℤ)) * X = dA p (C (p : ℤ)) * ((p : ℤ[X]) * X) := by ring
        rw [this]
        exact Ideal.mul_mem_left _ _ (pX_mem p)
    · rw [Set.mem_singleton_iff] at hx
      subst hx
      have h2 := hp.out.two_le
      obtain ⟨k, rfl⟩ : ∃ k, p = k + 1 := ⟨p - 1, by omega⟩
      exact dA_Xpow (k + 1) k (by omega)
  | zero => rw [dA_zero]; exact Ideal.zero_mem _
  | add x y hx hy ihx ihy =>
    rw [dA_add]
    exact Ideal.sub_mem _ (Ideal.add_mem _ ihx ihy) (sum_mem_of_right p x y hy)
  | smul a x hx ihx =>
    rw [smul_eq_mul, dA_mul]
    refine Ideal.add_mem _ (Ideal.add_mem _ ?_ ?_) ?_
    · exact Ideal.mul_mem_left _ _ ihx
    · exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_of_mem _ hx _ hp.out.pos)
    · exact Ideal.mul_mem_left _ _ ihx

lemma dA_congr (a b : ℤ[X]) (h : a - b ∈ I p) : dA p a - dA p b ∈ I p := by
  have : a = b + (a - b) := by ring
  rw [this, dA_add]
  have h1 := dA_mem p _ h
  have h2 := sum_mem_of_right p b (a - b) h
  have : dA p b + dA p (a - b) - ∑ i ∈ Finset.Ioo 0 p, ((p.choose i / p : ℕ) : ℤ[X]) * b ^ i * (a - b) ^ (p - i) - dA p b
    = dA p (a - b) - ∑ i ∈ Finset.Ioo 0 p, ((p.choose i / p : ℕ) : ℤ[X]) * b ^ i * (a - b) ^ (p - i) := by ring
  rw [this]
  exact Ideal.sub_mem _ h1 h2

noncomputable def dR (r : Rp p) : Rp p :=
  Ideal.Quotient.mk (I p) (dA p (Function.surjInv Ideal.Quotient.mk_surjective r))

lemma dR_mk (a : ℤ[X]) : dR p (Ideal.Quotient.mk (I p) a) = Ideal.Quotient.mk (I p) (dA p a) := by
  unfold dR
  apply Ideal.Quotient.eq.mpr
  apply dA_congr
  apply Ideal.Quotient.eq.mp
  exact Function.surjInv_eq Ideal.Quotient.mk_surjective _

end MO365830

theorem OMA.solution : type_of% @OMA.S_mo_365830.main := by
  intro p hp
  have := Fact.mk hp
  refine ⟨MO365830.dR p, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [← map_zero (Ideal.Quotient.mk _), MO365830.dR_mk, MO365830.dA_zero, map_zero]
  · rw [← map_one (Ideal.Quotient.mk _), MO365830.dR_mk, MO365830.dA_one, map_zero]
  · intro r s
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective r
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective s
    rw [← map_mul, MO365830.dR_mk, MO365830.dR_mk, MO365830.dR_mk, MO365830.dA_mul]
    simp only [map_add, map_mul, map_pow, map_natCast]
  · intro r s
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective r
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective s
    rw [← map_add, MO365830.dR_mk, MO365830.dR_mk, MO365830.dR_mk, MO365830.dA_add]
    simp only [map_add, map_mul, map_pow, map_natCast, map_sub, map_sum]
  · rw [MO365830.dR_mk, MO365830.dA_X]
