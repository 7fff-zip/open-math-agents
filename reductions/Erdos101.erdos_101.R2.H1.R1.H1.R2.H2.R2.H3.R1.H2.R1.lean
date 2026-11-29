import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R2_H2_R2_H3_R1

namespace OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R2_H2_R2_H3_R1_H2_R1

open EuclideanGeometry
open scoped BigOperators Classical

/-- Extract a dense subfamily with nonzero weights on X and Z for the coefficient
of X. In the X–Z incidence graph this is a multiplicative potential problem. -/
def H1 : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ S : Finset ℝ²,
    N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
    (5 ≤ S.card → (linesWithPointsFor 4 (S : Set ℝ²)).ncard ≤
      (linesWithPointsFor 2 (S : Set ℝ²)).ncard) →
    ∀ S1 S2 S3 : Finset ℝ²,
      S1 ⊆ S ∧ S2 ⊆ S ∧ S3 ⊆ S ∧
        Disjoint S1 S2 ∧ Disjoint S1 S3 ∧ Disjoint S2 S3 →
    ∀ T : Finset (S × S × S), ρ * (S.card : ℝ) ^ 2 ≤ T.card →
      (T : Set (S × S × S)).InjOn
        (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) →
      (∀ e ∈ T, (e.1 : ℝ²) ∈ S1 ∧ (e.2.1 : ℝ²) ∈ S2 ∧ (e.2.2 : ℝ²) ∈ S3 ∧
        line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        (e.2.2 : ℝ²) ∈ line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) →
      (∀ x : S, (T.filter (fun e => e.1 = x)).card ≤ S.card) →
      ρ ^ 2 * (S.card : ℝ) ^ 3 ≤ ∑ x : S, ((T.filter (fun e => e.1 = x)).card : ℝ) ^ 2 →
      (∃ y₀ : S, ρ * S.card ≤ (T.filter (fun e => e.2.1 = y₀)).card ∧
        ((T.filter (fun e => e.2.1 = y₀)).image (fun e => e.1)).card =
          (T.filter (fun e => e.2.1 = y₀)).card) →
    ∀ r : S × S × S → ℝ,
      (∀ e ∈ T, (e.2.2 : ℝ²) = (1 - r e) • (e.1 : ℝ²) + r e • (e.2.1 : ℝ²)) →
    ∃ W ⊆ T, δ * (S.card : ℝ) ^ 2 ≤ W.card ∧
      ∃ a d : ℝ² → ℝˣ, ∀ e ∈ W, (1 - r e) * (d e.2.2 : ℝ) = (a e.1 : ℝ)

/-- For a family equipped with these potentials, find a common anchor edge and a
dense collection of rectangles through it. The product of opposite labels
must agree, with label given by the coefficient of Y times the Z-weight. -/
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ, ∀ S : Finset ℝ²,
    N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
    (5 ≤ S.card → (linesWithPointsFor 4 (S : Set ℝ²)).ncard ≤
      (linesWithPointsFor 2 (S : Set ℝ²)).ncard) →
    ∀ S1 S2 S3 : Finset ℝ²,
      S1 ⊆ S ∧ S2 ⊆ S ∧ S3 ⊆ S ∧
        Disjoint S1 S2 ∧ Disjoint S1 S3 ∧ Disjoint S2 S3 →
    ∀ W : Finset (S × S × S), δ * (S.card : ℝ) ^ 2 ≤ W.card →
      (W : Set (S × S × S)).InjOn
        (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) →
      (∀ e ∈ W, (e.1 : ℝ²) ∈ S1 ∧ (e.2.1 : ℝ²) ∈ S2 ∧ (e.2.2 : ℝ²) ∈ S3 ∧
        line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        (e.2.2 : ℝ²) ∈ line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) →
    ∀ (r : S × S × S → ℝ) (a d : ℝ² → ℝˣ),
      (∀ e ∈ W, (e.2.2 : ℝ²) = (1 - r e) • (e.1 : ℝ²) + r e • (e.2.1 : ℝ²)) →
      (∀ e ∈ W, (1 - r e) * (d e.2.2 : ℝ) = (a e.1 : ℝ)) →
    ∃ U ⊆ W, η * (S.card : ℝ) ^ 2 ≤ U.card ∧
      ∃ e₀ ∈ W, ∃ row col : ℝ² → S × S × S, ∀ e ∈ U,
        let u := row e.1
        let v := col e.2.1
        let q := fun f : S × S × S => r f * (d f.2.2 : ℝ)
        u ∈ W ∧ v ∈ W ∧ u.1 = e.1 ∧ u.2.1 = e₀.2.1 ∧
          v.1 = e₀.1 ∧ v.2.1 = e.2.1 ∧ q e * q e₀ = q u * q v

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R2_H2_R2_H3_R1.H2 := by
  classical
  intro potential rectangles ρ hρ
  obtain ⟨δ, hδ, N₁, potential⟩ := potential ρ hρ
  obtain ⟨η, hη, N₂, rectangles⟩ := rectangles δ hδ
  refine ⟨η, hη, max N₁ N₂, ?_⟩
  intro S hN hcap hmel S1 S2 S3 hparts T hdense hinj hgeo hdeg hsq hstar
  have hex (e : S × S × S) : ∃ r : ℝ, r ≠ 0 ∧
      (e ∈ T → (e.2.2 : ℝ²) = (1 - r) • (e.1 : ℝ²) + r • (e.2.1 : ℝ²)) := by
    by_cases he : e ∈ T
    · obtain ⟨r, hr⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp (hgeo e he).2.2.2.2
      have hform : (e.2.2 : ℝ²) = (1 - r) • (e.1 : ℝ²) + r • (e.2.1 : ℝ²) := by
        simpa only [AffineMap.lineMap_apply_module] using hr.symm
      refine ⟨r, ?_, fun _ => hform⟩
      intro hzero
      subst r
      have heq : (e.2.2 : ℝ²) = (e.1 : ℝ²) := by simpa using hform
      exact Finset.disjoint_left.mp hparts.2.2.2.2.1 (hgeo e he).1
        (heq ▸ (hgeo e he).2.2.1)
    · exact ⟨1, one_ne_zero, fun ht => (he ht).elim⟩
  choose r hrzero hr using hex
  obtain ⟨W, hWT, hW, a, d, hpotential⟩ :=
    potential S ((le_max_left _ _).trans hN) hcap hmel S1 S2 S3 hparts T hdense
      hinj hgeo hdeg hsq hstar r hr
  obtain ⟨U, hUW, hU, e₀, _, row, col, hrect⟩ :=
    rectangles S ((le_max_right _ _).trans hN) hcap hmel S1 S2 S3 hparts W hW
      (hinj.mono hWT) (fun e he => hgeo e (hWT he)) r a d
      (fun e he => hr e (hWT he)) hpotential
  let q (e : S × S × S) : ℝˣ := Units.mk0 (r e) (hrzero e) * d e.2.2
  let b (x : ℝ²) : ℝˣ := q (row x)
  let c (y : ℝ²) : ℝˣ := q (col y) / q e₀
  have hb (e : S × S × S) (he : e ∈ U) :
      r e * (d e.2.2 : ℝ) = (b e.1 : ℝ) * (c e.2.1 : ℝ) := by
    have hm : q e * q e₀ = q (row e.1) * q (col e.2.1) := by
      apply Units.ext
      exact (hrect e he).2.2.2.2.2.2
    have hf : q e = b e.1 * c e.2.1 := by
      change q e = q (row e.1) * (q (col e.2.1) / q e₀)
      rw [← mul_div_assoc, eq_div_iff_mul_eq']
      exact hm
    exact congrArg (fun w : ℝˣ => (w : ℝ)) hf
  let K : ℝ := 1 + ∑ x ∈ S, |(b x : ℝ)|
  have hK : 0 < K := by
    have hn : 0 ≤ ∑ x ∈ S, |(b x : ℝ)| := Finset.sum_nonneg fun x _ => abs_nonneg _
    dsimp [K]
    linarith
  have hbK (x : ℝ²) (hx : x ∈ S) : (b x : ℝ) < K := by
    have hs : |(b x : ℝ)| ≤ ∑ y ∈ S, |(b y : ℝ)| :=
      Finset.single_le_sum (fun y _ => abs_nonneg (b y : ℝ)) hx
    have hle := (le_abs_self (b x : ℝ)).trans hs
    dsimp [K]
    linarith
  let k : ℝˣ := Units.mk0 K hK.ne'
  let s (x : ℝ²) : ℝˣ := b x / k
  have hs (x : ℝ²) (hx : x ∈ S) : s x ≠ 1 := by
    intro he
    have hbk : b x = k := div_eq_one.mp he
    exact (hbK x hx).ne (congrArg (fun w : ℝˣ => (w : ℝ)) hbk)
  have hs0 (x : ℝ²) (hx : x ∈ S1) : 1 - (s x : ℝ) ≠ 0 := by
    intro hz
    exact hs x (hparts.1 hx) (Units.ext (eq_of_sub_eq_zero hz).symm)
  let h (x : ℝ²) : ℝˣ :=
    if hx : x ∈ S1 then a x / Units.mk0 (1 - (s x : ℝ)) (hs0 x hx)
    else if x ∈ S2 then k * c x else d x
  refine ⟨U, hUW.trans hWT, hU, h, s, hs, ?_⟩
  intro e he t ht
  have heT := hWT (hUW he)
  obtain ⟨hx, hy, hz, _, _⟩ := hgeo e heT
  have hxy : (e.1 : ℝ²) ≠ (e.2.1 : ℝ²) := by
    intro hEq
    exact Finset.disjoint_left.mp hparts.2.2.2.1 hx (hEq.symm ▸ hy)
  have htr : t = r e := AffineMap.lineMap_injective ℝ hxy (by
    simpa only [AffineMap.lineMap_apply_module] using ht.symm.trans (hr e heT))
  subst t
  have hy₁ : (e.2.1 : ℝ²) ∉ S1 := fun hm =>
    Finset.disjoint_left.mp hparts.2.2.2.1 hm hy
  have hz₁ : (e.2.2 : ℝ²) ∉ S1 := fun hm =>
    Finset.disjoint_left.mp hparts.2.2.2.2.1 hm hz
  have hz₂ : (e.2.2 : ℝ²) ∉ S2 := fun hm =>
    Finset.disjoint_left.mp hparts.2.2.2.2.2 hm hz
  have hxval : h e.1 = a e.1 / Units.mk0 (1 - (s e.1 : ℝ)) (hs0 e.1 hx) := dif_pos hx
  have hyval : h e.2.1 = k * c e.2.1 := by simp [h, hy₁, hy]
  have hzval : h e.2.2 = d e.2.2 := by simp [h, hz₁, hz₂]
  have hfirst : (1 - (s e.1 : ℝ)) * (h e.1 : ℝ) = (a e.1 : ℝ) := by
    rw [mul_comm]
    exact congrArg (fun w : ℝˣ => (w : ℝ))
      ((eq_div_iff_mul_eq').mp hxval)
  have hsecond : r e * (h e.2.2 : ℝ) = (s e.1 : ℝ) * (h e.2.1 : ℝ) := by
    rw [hzval, hb e he, hyval]
    have hcancel : s e.1 * (k * c e.2.1) = b e.1 * c e.2.1 := by
      rw [← mul_assoc]
      simp [s]
    exact (congrArg (fun w : ℝˣ => (w : ℝ)) hcancel).symm
  refine ⟨?_, hsecond⟩
  rw [← hsecond, hfirst, ← hpotential e (hUW he), hzval]
  ring

end OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R2_H2_R2_H3_R1_H2_R1
