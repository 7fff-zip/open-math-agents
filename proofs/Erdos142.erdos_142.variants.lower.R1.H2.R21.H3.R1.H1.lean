import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R21_H3_R1
import Mathlib

/-! Popular integer midpoints with radii restricted to multiples of a prescribed modulus.
The original formal proof of the midpoint bound is by @futurum-dev. -/

namespace OMA.Erdos142MidpointModulus

open Finset

private def orderedPairs (T : Finset ℕ) (m : ℕ) : Finset (ℕ × ℕ) :=
  (T ×ˢ T).filter fun z => z.1 < z.2 ∧ z.1 % m = z.2 % m

private theorem mem_orderedPairs {T : Finset ℕ} {m : ℕ} {z : ℕ × ℕ} :
    z ∈ orderedPairs T m ↔ z.1 ∈ T ∧ z.2 ∈ T ∧ z.1 < z.2 ∧ z.1 % m = z.2 % m := by
  simp only [orderedPairs, mem_filter, mem_product, and_assoc]

private theorem ordered_count (T : Finset ℕ) {m : ℕ} (hm : 0 < m) :
    T.card ^ 2 ≤ m * (T.card + 2 * (orderedPairs T m).card) := by
  let P := (T ×ˢ T).filter fun p => p.1 % m = p.2 % m
  let D := T.image fun n => (n,n)
  let Q := orderedPairs T m
  let E (i : ℕ) := T.filter fun n => n % m = i
  have hE : T.card = ∑ i ∈ range m, (E i).card :=
    card_eq_sum_card_fiberwise (fun n _ => mem_range.mpr (Nat.mod_lt n hm))
  have hP : P.card = ∑ i ∈ range m, (E i).card ^ 2 := by
    rw [card_eq_sum_card_fiberwise (f := fun p => p.1 % m)
      (t := range m) (fun p _ => mem_range.mpr (Nat.mod_lt p.1 hm))]
    apply sum_congr rfl
    intro i _
    have h : P.filter (fun p => p.1 % m = i) = (E i) ×ˢ (E i) := by
      ext p
      simp only [P, E, mem_filter, mem_product, and_assoc]
      constructor
      · rintro ⟨h₁,h₂,hmod,hi⟩
        exact ⟨h₁,hi,h₂,hmod.symm.trans hi⟩
      · rintro ⟨h₁,hi,h₂,hj⟩
        exact ⟨h₁,h₂,hi.trans hj.symm,hi⟩
    rw [h, card_product, pow_two]
  have hcover : P ⊆ (D ∪ Q) ∪ Q.image Prod.swap := by
    rintro ⟨x,y⟩ hp
    obtain ⟨h, hmod⟩ := mem_filter.mp hp
    obtain ⟨hx,hy⟩ := mem_product.mp h
    rcases lt_trichotomy x y with hxy | rfl | hyx
    · exact mem_union_left _ (mem_union_right _ (mem_orderedPairs.mpr ⟨hx,hy,hxy,hmod⟩))
    · exact mem_union_left _ (mem_union_left _ (mem_image.mpr ⟨x,hx,rfl⟩))
    · exact mem_union_right _ (mem_image.mpr ⟨(y,x),
        mem_orderedPairs.mpr ⟨hy,hx,hyx,hmod.symm⟩,rfl⟩)
  have hcard : P.card ≤ T.card + 2*Q.card := by
    have h := card_le_card hcover
    have h₁ := card_union_le (D ∪ Q) (Q.image Prod.swap)
    have h₂ := card_union_le D Q
    have h₃ : D.card ≤ T.card := card_image_le
    have h₄ : (Q.image Prod.swap).card ≤ Q.card := card_image_le
    omega
  calc
    T.card ^ 2 ≤ m * P.card := by
      have hcs := sq_sum_le_card_mul_sum_sq (s := range m) (f := fun i => (E i).card)
      rw [card_range] at hcs
      rw [hE, hP]
      exact hcs
    _ ≤ m * (T.card + 2 * Q.card) := Nat.mul_le_mul_left _ hcard

/-- The output radii are measured in units of q. The squared cardinality bound
loses only one factor of q, the same as the shortening of the radius interval. -/
theorem popular_midpoint_on_multiples {N q : ℕ} (hq : 0 < q)
    (T : Finset ℕ) (hT : T ⊆ Icc 1 N) (hsize : 4 * q ≤ T.card) :
    ∃ c ∈ Icc 1 N, ∃ R : Finset ℕ, R ⊆ Icc 1 (N / q) ∧
      T.card ^ 2 ≤ 8*q*N*R.card ∧
      ∀ r ∈ R, (∃ b ∈ T, b + q*r = c) ∧ c + q*r ∈ T := by
  let Q := orderedPairs T (2*q)
  let mid (p : ℕ × ℕ) := (p.1+p.2)/2
  let rad (p : ℕ × ℕ) := (p.2-p.1)/(2*q)
  let F c := Q.filter (fun p => mid p = c)
  have hb := card_le_card hT
  rw [Nat.card_Icc, Nat.add_sub_cancel] at hb
  have hN : 1 ≤ N := by omega
  obtain ⟨c,hc,hmax⟩ := exists_max_image (Icc 1 N) (fun j => (F j).card)
    ⟨1,mem_Icc.mpr ⟨le_rfl,hN⟩⟩
  have hmap (p : ℕ × ℕ) (hp : p ∈ Q) : mid p ∈ Icc 1 N := by
    obtain ⟨ha,hb,_,_⟩ := mem_orderedPairs.mp hp
    have ha' := mem_Icc.mp (hT ha)
    have hb' := mem_Icc.mp (hT hb)
    dsimp [mid]
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  have hbound : Q.card ≤ N * (F c).card := by
    rw [card_eq_sum_card_fiberwise hmap]
    simpa [F, Nat.card_Icc, smul_eq_mul] using sum_le_card_nsmul (Icc 1 N) (fun i => (F i).card) _ hmax
  have endpoints (p : ℕ × ℕ) (hp : p ∈ F c) :
      p.1 ∈ T ∧ p.2 ∈ T ∧ 0 < rad p ∧ p.1 + q*rad p = c ∧ c+q*rad p = p.2 := by
    obtain ⟨hQ,hmid⟩ := mem_filter.mp hp
    obtain ⟨ha,hb,hab,hm⟩ := mem_orderedPairs.mp hQ
    have hd := (Nat.modEq_iff_dvd' hab.le).mp hm
    have he : p.2-p.1 = rad p*(2*q) := (Nat.div_mul_cancel hd).symm
    change (p.1+p.2)/2=c at hmid
    have ha' : p.1 + 2*(q*rad p) = p.2 := by nlinarith only [he, Nat.sub_add_cancel hab.le]
    have hrad : 0 < rad p := by
      by_contra! h
      have hh : rad p = 0 := by omega
      rw [hh, mul_zero, mul_zero, add_zero] at ha'
      omega
    exact ⟨ha,hb,hrad,by omega,by omega⟩
  have hrad : Set.InjOn rad (F c : Set (ℕ × ℕ)) := by
    intro p hp p' hp' he
    obtain ⟨_,_,_,h₁,h₂⟩ := endpoints p (mem_coe.mp hp)
    obtain ⟨_,_,_,h₁',h₂'⟩ := endpoints p' (mem_coe.mp hp')
    rw [he] at h₁ h₂
    exact Prod.ext (by omega) (by omega)
  refine ⟨c,hc,(F c).image rad,?_,?_,?_⟩
  · intro r hr
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hr
    obtain ⟨_,hb,hpos,_,hend⟩ := endpoints p hp
    have hN := (mem_Icc.mp (hT hb)).2
    exact mem_Icc.mpr ⟨hpos,(Nat.le_div_iff_mul_le hq).2 (by rw [mul_comm]; omega)⟩
  · rw [card_image_of_injOn hrad]
    have h := ordered_count T (m := 2*q) (by omega)
    change T.card^2 ≤ (2*q)*(T.card+2*Q.card) at h
    have hcq := Nat.mul_le_mul_left (4*q) hbound
    have hf := Nat.mul_le_mul_right T.card hsize
    nlinarith only [h,hcq,hf]
  · intro r hr
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hr
    obtain ⟨ha,hb,_,h₁,h₂⟩ := endpoints p hp
    exact ⟨⟨p.1,ha,h₁⟩,h₂.symm ▸ hb⟩

end OMA.Erdos142MidpointModulus


theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R21_H3_R1.H1 := by
  intro N T hT ht
  obtain ⟨c, _, R, hR, hb, hr⟩ := OMA.Erdos142MidpointModulus.popular_midpoint_on_multiples
    (q := 1) (by decide) T hT (by simpa using ht)
  exact ⟨c, R, by simpa using hR, by simpa using hb, by simpa using hr⟩
