import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1
import Mathlib

-- Step Erdos101.erdos_101.R1.H1.R1.H1.R1.H2.R2.H2.R1.H1.R1.H1: one base point serves half of F. Choose
-- for every a in F a witness x a in W1 on the line bc. Three distinct witnesses together with b and c
-- would be five distinct points of W1 u W2 u W3 on one line (the parts are disjoint), which the
-- five-point condition forbids, so the witnesses take at most two values. The largest fiber of
-- a -> x a therefore has at least |F| / 2 elements, and its common witness works for all of them.

namespace OMAStepE101BasePoint

open Finset EuclideanGeometry
open scoped Classical

theorem collinear_of_subset_line {s : Set ℝ²} {p q : ℝ²} (h : s ⊆ line[ℝ, p, q]) :
    Collinear ℝ s := by
  have hc : Collinear ℝ (insert p s) := by
    rw [collinear_iff_of_mem (Set.mem_insert p s)]
    refine ⟨q -ᵥ p, fun z hz => ?_⟩
    rcases hz with rfl | hz
    · exact ⟨0, by simp⟩
    · obtain ⟨r, hr⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp (h hz)
      exact ⟨r, by rw [← hr, AffineMap.lineMap_apply]⟩
  exact hc.subset (Set.subset_insert p s)

/-- At most two points of `W1` lie on the line through `b ∈ W2` and `c ∈ W3`. -/
theorem card_on_line_le_two (W1 W2 W3 : Finset ℝ²) (h12 : Disjoint W1 W2) (h13 : Disjoint W1 W3)
    (h23 : Disjoint W2 W3) (hNC : NonCollinearFor 5 ((W1 ∪ W2 ∪ W3 : Finset ℝ²) : Set ℝ²))
    {b c : ℝ²} (hb : b ∈ W2) (hc : c ∈ W3) (X : Finset ℝ²) (hX : X ⊆ W1)
    (hXl : ∀ x ∈ X, x ∈ line[ℝ, b, c]) : X.card ≤ 2 := by
  by_contra h
  push_neg at h
  obtain ⟨A, hA, hAcard⟩ := exists_subset_card_eq (show 3 ≤ X.card by omega)
  have hbA : b ∉ A := fun hbA => disjoint_left.mp h12 (hX (hA hbA)) hb
  have hcA : c ∉ A := fun hcA => disjoint_left.mp h13 (hX (hA hcA)) hc
  have hbc : b ≠ c := fun hbc => disjoint_left.mp h23 hb (hbc ▸ hc)
  have hbcA : b ∉ insert c A := by
    rw [mem_insert]
    rintro (h' | h')
    · exact hbc h'
    · exact hbA h'
  have hcard : (insert b (insert c A)).card = 5 := by
    rw [card_insert_of_notMem hbcA, card_insert_of_notMem hcA, hAcard]
  have hsub : (↑(insert b (insert c A)) : Set ℝ²) ⊆ ↑(W1 ∪ W2 ∪ W3) := by
    intro z hz
    rw [mem_coe, mem_insert, mem_insert] at hz
    rw [mem_coe, mem_union, mem_union]
    rcases hz with h' | h' | h'
    · exact Or.inl (Or.inr (h' ▸ hb))
    · exact Or.inr (h' ▸ hc)
    · exact Or.inl (Or.inl (hX (hA h')))
  have hline : (↑(insert b (insert c A)) : Set ℝ²) ⊆ line[ℝ, b, c] := by
    intro z hz
    rw [mem_coe, mem_insert, mem_insert] at hz
    rcases hz with h' | h' | h'
    · rw [h']
      exact left_mem_affineSpan_pair ℝ _ _
    · rw [h']
      exact right_mem_affineSpan_pair ℝ _ _
    · exact hXl z (hA h')
  exact hNC _ hsub (finite_toSet _) (by rw [Set.ncard_coe_finset, hcard])
    (collinear_of_subset_line hline)

theorem main (W1 W2 W3 : Finset ℝ²) (h12 : Disjoint W1 W2) (h13 : Disjoint W1 W3)
    (h23 : Disjoint W2 W3) (hNC : NonCollinearFor 5 ((W1 ∪ W2 ∪ W3 : Finset ℝ²) : Set ℝ²))
    (b : W2) (c : W3) (F : Finset W1)
    (hF : ∀ a ∈ F, ∃ x : W1, (x : ℝ²) ∈ line[ℝ, (b : ℝ²), (c : ℝ²)] ∧
        ∃ y : W2, ∃ z : W3,
          (y : ℝ²) ∈ line[ℝ, (a : ℝ²), (c : ℝ²)] ∧
          (z : ℝ²) ∈ line[ℝ, (a : ℝ²), (b : ℝ²)] ∧
          (z : ℝ²) ∉ line[ℝ, (x : ℝ²), (y : ℝ²)])
    (hFne : F.Nonempty) :
    ∃ x : W1, (x : ℝ²) ∈ line[ℝ, (b : ℝ²), (c : ℝ²)] ∧
        ∃ S : Finset W1, S ⊆ F ∧ F.card ≤ 2 * S.card ∧
          ∀ a ∈ S, ∃ y : W2, ∃ z : W3,
            (y : ℝ²) ∈ line[ℝ, (a : ℝ²), (c : ℝ²)] ∧
            (z : ℝ²) ∈ line[ℝ, (a : ℝ²), (b : ℝ²)] ∧
            (z : ℝ²) ∉ line[ℝ, (x : ℝ²), (y : ℝ²)] := by
  obtain ⟨a0, ha0⟩ := hFne
  have : Nonempty W1 := ⟨a0⟩
  choose! xf hxf using hF
  have hXne : (F.image xf).Nonempty := ⟨xf a0, mem_image_of_mem xf ha0⟩
  have hX2 : (F.image xf).card ≤ 2 := by
    rw [← card_map (Function.Embedding.subtype _)]
    apply card_on_line_le_two W1 W2 W3 h12 h13 h23 hNC b.2 c.2
    · intro z hz
      obtain ⟨x, _, rfl⟩ := mem_map.mp hz
      exact x.2
    · intro z hz
      obtain ⟨x, hx, rfl⟩ := mem_map.mp hz
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
      exact (hxf a ha).1
  obtain ⟨x, hx, hmax⟩ :=
    exists_max_image (F.image xf) (fun x => (F.filter (fun a => xf a = x)).card) hXne
  have hsum : F.card = ∑ x ∈ F.image xf, (F.filter (fun a => xf a = x)).card :=
    card_eq_sum_card_fiberwise (fun a ha => mem_coe.mpr (mem_image_of_mem xf (mem_coe.mp ha)))
  have hle : F.card ≤ (F.image xf).card * (F.filter (fun a => xf a = x)).card := by
    rw [hsum]
    have := sum_le_card_nsmul (F.image xf) (fun x => (F.filter (fun a => xf a = x)).card) _ hmax
    rwa [smul_eq_mul] at this
  obtain ⟨a1, ha1, rfl⟩ := mem_image.mp hx
  refine ⟨xf a1, (hxf a1 ha1).1, F.filter (fun a => xf a = xf a1), filter_subset _ _, ?_, ?_⟩
  · calc F.card ≤ (F.image xf).card * (F.filter (fun a => xf a = xf a1)).card := hle
      _ ≤ 2 * (F.filter (fun a => xf a = xf a1)).card := Nat.mul_le_mul_right _ hX2
  · intro a ha
    obtain ⟨haF, hax⟩ := mem_filter.mp ha
    have hw := (hxf a haF).2
    rw [hax] at hw
    exact hw

end OMAStepE101BasePoint

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.H1 := by
  intro W1 W2 W3 h12 h13 h23 hNC b c F hF hFne
  exact OMAStepE101BasePoint.main W1 W2 W3 h12 h13 h23 hNC b c F hF hFne
