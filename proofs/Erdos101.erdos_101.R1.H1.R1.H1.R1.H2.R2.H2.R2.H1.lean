import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R2_H2_R2
import Mathlib

namespace OMAProof56874H1

open EuclideanGeometry MvPolynomial
open scoped Classical BigOperators

theorem main : OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R2_H2_R2.H1 := by
  intro η hη
  refine ⟨1, ?_⟩
  intro W1 W2 W3 hd12 hd13 hd23 hN hcap C P _ hfib hC ab hab
  choose hnot xf yf zf hx hy hz hxy using hC
  set S0 := (Finset.univ : Finset W3).filter (fun c => (ab.1, ab.2, c) ∈ C) with hS0
  let zc : W3 → W3 := fun c => if h : (ab.1, ab.2, c) ∈ C then zf (ab.1, ab.2, c) h else c
  have hzc_eq : ∀ c (h : (ab.1, ab.2, c) ∈ C), zc c = zf (ab.1, ab.2, c) h := fun c h => dif_pos h
  have hzc : ∀ c ∈ S0, (zc c : ℝ²) ∈ line[ℝ, (ab.1 : ℝ²), (ab.2 : ℝ²)] := by
    intro c hc
    have h := (Finset.mem_filter.mp hc).2
    rw [hzc_eq c h]
    exact hz _ h
  set Z := S0.image zc with hZ
  have hab_ne : (ab.1 : ℝ²) ≠ (ab.2 : ℝ²) := fun e =>
    Finset.disjoint_left.mp hd12 ab.1.2 (e ▸ ab.2.2)
  have hZ2 : Z.card ≤ 2 := by
    by_contra hgt
    push Not at hgt
    set Zp : Finset ℝ² := Z.map (Function.Embedding.subtype _) with hZp
    have hZpline : ∀ p ∈ (Zp : Set ℝ²), p ∈ line[ℝ, (ab.1 : ℝ²), (ab.2 : ℝ²)] := by
      intro p hp
      rw [Finset.mem_coe, Finset.mem_map] at hp
      obtain ⟨z, hz', rfl⟩ := hp
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hz'
      exact hzc c hc
    have hZpW3 : ∀ p ∈ Zp, p ∈ W3 := by
      intro p hp
      obtain ⟨z, _, rfl⟩ := Finset.mem_map.mp hp
      exact z.2
    set A : Finset ℝ² := insert (ab.1 : ℝ²) (insert (ab.2 : ℝ²) Zp) with hA
    have hAcol : Collinear ℝ (A : Set ℝ²) := by
      rw [collinear_iff_exists_forall_eq_smul_vadd]
      refine ⟨(ab.1 : ℝ²), (ab.2 : ℝ²) -ᵥ (ab.1 : ℝ²), ?_⟩
      intro p hp
      have hpl : p ∈ line[ℝ, (ab.1 : ℝ²), (ab.2 : ℝ²)] := by
        rw [Finset.mem_coe, hA] at hp
        rcases Finset.mem_insert.mp hp with rfl | hp
        · exact left_mem_affineSpan_pair ℝ _ _
        rcases Finset.mem_insert.mp hp with rfl | hp
        · exact right_mem_affineSpan_pair ℝ _ _
        · exact hZpline p (Finset.mem_coe.mpr hp)
      obtain ⟨r, hr⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hpl
      refine ⟨r, ?_⟩
      rw [AffineMap.lineMap_apply] at hr
      exact hr.symm
    have haZ : (ab.1 : ℝ²) ∉ Zp := fun h =>
      Finset.disjoint_left.mp hd13 ab.1.2 (hZpW3 _ h)
    have hbZ : (ab.2 : ℝ²) ∉ Zp := fun h =>
      Finset.disjoint_left.mp hd23 ab.2.2 (hZpW3 _ h)
    have hAcard : A.card = Z.card + 2 := by
      rw [hA, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem hbZ, Finset.card_map]
      intro h
      rcases Finset.mem_insert.mp h with h | h
      · exact hab_ne h
      · exact haZ h
    have hAU : A ⊆ W1 ∪ W2 ∪ W3 := by
      intro p hp
      rcases Finset.mem_insert.mp hp with rfl | hp
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ ab.1.2)
      rcases Finset.mem_insert.mp hp with rfl | hp
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ ab.2.2)
      · exact Finset.mem_union_right _ (hZpW3 _ hp)
    obtain ⟨B, hBA, hB5⟩ := Finset.exists_subset_card_eq (show 5 ≤ A.card by omega)
    exact hcap (B : Set ℝ²) (Finset.coe_subset.mpr (hBA.trans hAU)) B.finite_toSet
      (by rw [Set.ncard_coe_finset, hB5]) (hAcol.subset (Finset.coe_subset.mpr hBA))
  have hn : (1 : ℝ) ≤ (W1 ∪ W2 ∪ W3).card := by exact_mod_cast hN
  have hS0c : η * ((W1 ∪ W2 ∪ W3).card : ℝ) ≤ S0.card := hfib ab hab
  have hS0pos : 0 < S0.card := by
    have h0 : 0 < η * ((W1 ∪ W2 ∪ W3).card : ℝ) := by positivity
    exact_mod_cast (lt_of_lt_of_le h0 hS0c)
  obtain ⟨c0, hc0⟩ := Finset.card_pos.mp hS0pos
  have hZne : Z.Nonempty := ⟨zc c0, Finset.mem_image_of_mem _ hc0⟩
  obtain ⟨z0, hz0Z, hmax⟩ := Z.exists_max_image (fun z => (S0.filter (fun c => zc c = z)).card) hZne
  have hsum : S0.card = ∑ z ∈ Z, (S0.filter (fun c => zc c = z)).card :=
    Finset.card_eq_sum_card_image zc S0
  have hle : ∑ z ∈ Z, (S0.filter (fun c => zc c = z)).card ≤
      Z.card * (S0.filter (fun c => zc c = z0)).card := by
    have := Finset.sum_le_card_nsmul Z (fun z => (S0.filter (fun c => zc c = z)).card) _ hmax
    simpa using this
  have h2 : S0.card ≤ 2 * (S0.filter (fun c => zc c = z0)).card := by
    rw [hsum]
    exact hle.trans (Nat.mul_le_mul_right _ hZ2)
  obtain ⟨c1, hc1, hc1z⟩ := Finset.mem_image.mp hz0Z
  refine ⟨z0, ?_, S0.filter (fun c => zc c = z0), ?_, ?_⟩
  · rw [← hc1z]; exact hzc c1 hc1
  · have h2R : (S0.card : ℝ) ≤ 2 * ((S0.filter (fun c => zc c = z0)).card : ℝ) := by
      exact_mod_cast h2
    linarith
  · intro c hc
    obtain ⟨hcS0, hcz⟩ := Finset.mem_filter.mp hc
    have h := (Finset.mem_filter.mp hcS0).2
    refine ⟨h, xf _ h, yf _ h, hx _ h, hy _ h, ?_⟩
    rw [← hcz, hzc_eq c h]
    exact hxy _ h

end OMAProof56874H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R2_H2_R2.H1 := OMAProof56874H1.main
