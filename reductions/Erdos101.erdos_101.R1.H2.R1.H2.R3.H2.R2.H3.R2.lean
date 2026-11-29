import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H2_R3_H2_R2
import Mathlib

/-!
Bound the concurrent-secant count by the proper collinear-triple count.
The collinear-triple estimate is the only geometric asymptotic input. The two
endpoints already used on a line give a factor of two in the elementary cap.
The covering argument does not need the exact fiber identity or shear premise.
-/

namespace OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R3_H2_R2_H3_R2

open EuclideanGeometry MvPolynomial Finset
open scoped Classical

private noncomputable def secants (U V : Finset ℝ²) (z : ℝ²) : Finset (ℝ² × ℝ²) :=
  (U ×ˢ V).filter fun p => z ≠ p.1 ∧ z ≠ p.2 ∧ z ∈ line[ℝ, p.1, p.2]

-- The line cap and the two-secant covering lemma follow the merged sibling
-- reduction for the nonvertical case. Its notes #251193 and #254477 supplied them.
private lemma points_on_line_le (S : Finset ℝ²) (hS : NonCollinearFor 5 (S : Set ℝ²)) (a b : ℝ²) :
    (S.filter (fun p => p ∈ line[ℝ, a, b])).card ≤ 4 := by
  by_contra! h
  obtain ⟨T, hT, hcard⟩ := Finset.exists_subset_card_eq (show 5 ≤ _ from h)
  apply hS (T : Set ℝ²) (Finset.coe_subset.mpr (hT.trans (Finset.filter_subset ..)))
    T.finite_toSet (by simpa using hcard)
  apply (collinear_iff_exists_forall_eq_smul_vadd _).mpr
  refine ⟨a, b -ᵥ a, ?_⟩
  intro p hp
  obtain ⟨r, hr⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp (Finset.mem_filter.mp (hT hp)).2
  exact ⟨r, hr.symm⟩

/-- A quadruple witnessed at z comes from an ordered pair of secants through z.
Taking a union over witnesses counts each quadruple at least once. -/
private lemma count_two_secants {α β γ : Type*} (Q : Finset ((α × α) × (β × β)))
    (W : Finset γ) (P : γ → Finset (α × β)) (K : ℕ)
    (hw : ∀ q ∈ Q, ∃ z ∈ W, (q.1.1, q.2.1) ∈ P z ∧ (q.1.2, q.2.2) ∈ P z)
    (hk : ∀ z ∈ W, (P z).card ≤ K) :
    Q.card ≤ (∑ z ∈ W, (P z).card) * K := by
  classical
  let regroup (r : (α × β) × (α × β)) := ((r.1.1, r.2.1), (r.1.2, r.2.2))
  let boxes z := ((P z) ×ˢ (P z)).image regroup
  calc
    Q.card ≤ (W.biUnion boxes).card := by
      apply Finset.card_le_card
      intro q hq
      obtain ⟨z, hz, hp, hp'⟩ := hw q hq
      exact Finset.mem_biUnion.mpr ⟨z, hz, Finset.mem_image.mpr
        ⟨((q.1.1, q.2.1), (q.1.2, q.2.2)), Finset.mem_product.mpr ⟨hp, hp'⟩, rfl⟩⟩
    _ ≤ ∑ z ∈ W, (boxes z).card := Finset.card_biUnion_le
    _ ≤ ∑ z ∈ W, (P z).card * K := by
      apply Finset.sum_le_sum
      intro z hz
      exact Finset.card_image_le.trans ((Finset.card_product _ _).le.trans
        (Nat.mul_le_mul_left _ (hk z hz)))
    _ = _ := (Finset.sum_mul ..).symm

/-- A center sees at most two partners of each first endpoint. -/
def H1 : Prop := ∀ T U V : Finset ℝ², U ⊆ T → V ⊆ T → Disjoint U V →
  NonCollinearFor 5 (T : Set ℝ²) → ∀ z ∈ T,
    ((U ×ˢ V).filter (fun p => z ≠ p.1 ∧ z ≠ p.2 ∧ z ∈ line[ℝ, p.1, p.2])).card ≤ 2 * U.card

/-- The proper collinear-triple estimate for a mixed triple of nonline curves. -/
def H2 : Prop := ∀ d : ℕ, ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
  ∀ F G H : MvPolynomial (Fin 2) ℝ, Irreducible F → Irreducible G → Irreducible H →
    ¬ Associated F G → 2 ≤ F.totalDegree → 2 ≤ G.totalDegree → 2 ≤ H.totalDegree →
    F.totalDegree ≤ d → G.totalDegree ≤ d → H.totalDegree ≤ d →
    ∀ U V W : Finset ℝ², U.card ≤ n → V.card ≤ n → W.card ≤ n → Disjoint U V →
      (∀ x ∈ U, eval (fun i => x i) F = 0) →
      (∀ y ∈ V, eval (fun i => y i) G = 0) →
      (∀ z ∈ W, eval (fun i => z i) H = 0) →
      ((∑ z ∈ W, ((U ×ˢ V).filter (fun p => z ≠ p.1 ∧ z ≠ p.2 ∧ z ∈ line[ℝ, p.1, p.2])).card : ℕ) : ℝ)
        ≤ δ * (n : ℝ) ^ 2

/-- The finite cap is independent of the asymptotic incidence estimate. -/
theorem two_partners : H1 := by
  intro T U V huT hvT hd hcap z hzT
  change (secants U V z).card ≤ 2 * U.card
  let partner (u : ℝ²) := V.filter (fun v => z ≠ u ∧ z ≠ v ∧ z ∈ line[ℝ, u, v])
  let fiber (u : ℝ²) := ({u} : Finset ℝ²) ×ˢ partner u
  have hsub : secants U V z ⊆ U.biUnion fiber := by
    intro p hp
    obtain ⟨hUV, hp'⟩ := mem_filter.mp hp
    obtain ⟨hu, hv⟩ := mem_product.mp hUV
    exact mem_biUnion.mpr ⟨p.1, hu, mem_product.mpr ⟨mem_singleton_self _, mem_filter.mpr ⟨hv,hp'⟩⟩⟩
  have hpartner (u : ℝ²) (hu : u ∈ U) : (partner u).card ≤ 2 := by
    by_cases hzu : z = u
    · simp [partner, hzu]
    let L := T.filter (fun a => a ∈ line[ℝ, u, z])
    have huL : u ∈ L := mem_filter.mpr ⟨huT hu, left_mem_affineSpan_pair _ _ _⟩
    have hzL : z ∈ L := mem_filter.mpr ⟨hzT, right_mem_affineSpan_pair _ _ _⟩
    have hz' : z ∈ L.erase u := mem_erase.mpr ⟨hzu,hzL⟩
    have hs : partner u ⊆ (L.erase u).erase z := by
      intro v hv
      obtain ⟨hvV, _, hzv, hzuv⟩ := mem_filter.mp hv
      have huv : u ≠ v := fun e => (Finset.disjoint_left.mp hd) hu (e.symm ▸ hvV)
      have hl := affineSpan_pair_eq_of_mem_of_mem_of_ne (left_mem_affineSpan_pair _ _ _) hzuv (Ne.symm hzu)
      refine mem_erase.mpr ⟨hzv.symm, mem_erase.mpr ⟨huv.symm,mem_filter.mpr ⟨hvT hvV, ?_⟩⟩⟩
      rw [hl]
      exact right_mem_affineSpan_pair _ _ _
    have hL := points_on_line_le T hcap u z
    have h := card_le_card hs
    rw [card_erase_of_mem hz', card_erase_of_mem huL] at h
    change L.card ≤ 4 at hL
    omega
  calc
    (secants U V z).card ≤ (U.biUnion fiber).card := card_le_card hsub
    _ ≤ ∑ u ∈ U, (fiber u).card := card_biUnion_le
    _ ≤ ∑ _u ∈ U, 2 := sum_le_sum fun u hu => by simpa [fiber] using hpartner u hu
    _ = 2 * U.card := by simp [Nat.mul_comm]

private theorem secants_swap_card (U V : Finset ℝ²) (z : ℝ²) :
    (secants U V z).card = (secants V U z).card := by
  have hswap (A B : Finset ℝ²) (q : ℝ² × ℝ²) (hq : q ∈ secants A B z) :
      q.swap ∈ secants B A z := by
    obtain ⟨hab, hza, hzb, hz⟩ := mem_filter.mp hq
    obtain ⟨ha, hb⟩ := mem_product.mp hab
    have hline : line[ℝ, q.1, q.2] = line[ℝ, q.2, q.1] :=
      AffineSubspace.affineSpan_pair_comm
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hb, ha⟩, hzb, hza, hline ▸ hz⟩
  exact Finset.card_bij' (fun q _ => q.swap) (fun q _ => q.swap)
    (hswap U V) (hswap V U) (fun _ _ => rfl) (fun _ _ => rfl)

/-- The finite secant bound uses the smaller endpoint sample, with no size bound
on the center sample. -/
theorem unbalanced_secant_bound (hcap : H1) (T U V W : Finset ℝ²)
    (hu : U ⊆ T) (hv : V ⊆ T) (hw : W ⊆ T) (hd : Disjoint U V)
    (hT : NonCollinearFor 5 (T : Set ℝ²))
    (Q : Finset ((ℝ² × ℝ²) × (ℝ² × ℝ²))) :
    let P z := (U ×ˢ V).filter (fun p => z ≠ p.1 ∧ z ≠ p.2 ∧ z ∈ line[ℝ, p.1, p.2])
    (∀ q ∈ Q, ∃ z ∈ W, (q.1.1, q.2.1) ∈ P z ∧ (q.1.2, q.2.2) ∈ P z) →
    Q.card ≤ (∑ z ∈ W, (P z).card) * (2 * min U.card V.card) := by
  intro P hQ
  refine count_two_secants Q W P _ hQ fun z hz => ?_
  have hU : (P z).card ≤ 2 * U.card :=
    hcap T U V hu hv hd hT z (hw hz)
  have hV : (P z).card ≤ 2 * V.card := by
    change (secants U V z).card ≤ _
    rw [secants_swap_card]
    exact hcap T V U hv hu hd.symm hT z (hw hz)
  rcases le_total U.card V.card with h | h
  · simpa [min_eq_left h] using hU
  · simpa [min_eq_right h] using hV

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R3_H2_R2.H3 := by
  intro hcap htrip d η hη
  obtain ⟨N, hN⟩ := htrip d (η / 2) (by positivity)
  refine ⟨N, ?_⟩
  intro n hn F G H hF hG hH hFG hf2 hg2 hh2 hfD hgD hhD U V W hU hV hW hUV hNC hUF hVG hWH Q _ _ _
  let T := U ∪ V ∪ W
  have hT_U : U ⊆ T := subset_union_left.trans subset_union_left
  have hT_V : V ⊆ T := subset_union_right.trans subset_union_left
  have hT_W : W ⊆ T := subset_union_right
  let P (z : ℝ²) := secants U V z
  have hmap : ∀ q ∈ Q, ∃ z ∈ W, (q.1.1, q.2.1) ∈ P z ∧ (q.1.2, q.2.2) ∈ P z := by
    intro q hq
    obtain ⟨hm, _, _, _, z, hz, hza, hzv, hzb, hzw, hzL, hzL'⟩ := mem_filter.mp hq
    obtain ⟨hmU, hmV⟩ := mem_product.mp hm
    obtain ⟨hu, hu'⟩ := mem_product.mp hmU
    obtain ⟨hv, hv'⟩ := mem_product.mp hmV
    exact ⟨z,hz,mem_filter.mpr ⟨mem_product.mpr ⟨hu,hv⟩,hza,hzv,hzL⟩,
      mem_filter.mpr ⟨mem_product.mpr ⟨hu',hv'⟩,hzb,hzw,hzL'⟩⟩
  have hbalanced : 2 * min U.card V.card ≤ 2 * n :=
    Nat.mul_le_mul_left 2 ((min_le_left _ _).trans hU)
  have hnat := (unbalanced_secant_bound hcap T U V W hT_U hT_V hT_W hUV hNC Q hmap).trans
    (Nat.mul_le_mul_left (∑ z ∈ W, (P z).card) hbalanced)
  have hreal : (Q.card : ℝ) ≤ (∑ z ∈ W, (P z).card : ℕ) * (2 * (n : ℝ)) := by
    exact_mod_cast hnat
  have hsmall : (↑(∑ z ∈ W, (P z).card) : ℝ) ≤ (η / 2) * (n : ℝ) ^ 2 :=
    hN n hn F G H hF hG hH hFG hf2 hg2 hh2 hfD hgD hhD U V W hU hV hW hUV hUF hVG hWH
  calc
    (Q.card : ℝ) ≤ (↑(∑ z ∈ W, (P z).card) : ℝ) * (2 * (n : ℝ)) := hreal
    _ ≤ ((η / 2) * (n : ℝ) ^ 2) * (2 * (n : ℝ)) := mul_le_mul_of_nonneg_right hsmall (by positivity)
    _ = η * (n : ℝ) ^ 3 := by ring

end OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R3_H2_R2_H3_R2
