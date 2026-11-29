import OMAReductions.R_Erdos101_erdos_101_R10_H2_R1

open Finset
open scoped Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R10_H2_R1.H1 := by
  intro U C hU hC
  let d (u n : Fin 3 → ℝ) := n 0 * u 0 + n 1 * u 1 + n 2 * (1 - u 2)
  have h3 : ∑ u ∈ U, (C.filter (fun n => d u n = 0)).card = 4 * C.card := by
    have e := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := U) (t := C) (fun u n => d u n = 0)
    simp only [bipartiteAbove, bipartiteBelow] at e
    rw [e, sum_congr rfl fun n hn => (hC n hn).2, sum_const, smul_eq_mul, mul_comm]
  have h2 : ∀ u ∈ U, 3 * (C.filter (fun n => d u n = 0)).card ≤ U.card - 1 := fun u hu => by
    let Cu := C.filter (fun n => d u n = 0)
    let S n := (U.filter (fun v => d v n = 0)).erase u
    have hd : ∀ n ∈ Cu, (S n).card = 3 := fun n hn => by
      rw [mem_filter] at hn
      rw [card_erase_of_mem (mem_filter.mpr ⟨hu, hn.2⟩), (hC n hn.1).2]
    have hdisj : (Cu : Set (Fin 3 → ℝ)).PairwiseDisjoint S := fun n1 hn1 n2 hn2 hne =>
      disjoint_left.mpr fun v hv1 hv2 => by
        rw [mem_erase, mem_filter] at hv1 hv2
        rw [mem_coe, mem_filter] at hn1 hn2
        exact hne (OMA.R_Erdos101_erdos_101_R10.north_plane_unique_of_two_sphere_pts
          (hU u hu) (hU v hv1.2.1) hv1.1.symm (hC n1 hn1.1).1 (hC n2 hn2.1).1
          hn1.2 hv1.2.2 hn2.2 hv2.2.2)
    have hsub : Cu.biUnion S ⊆ U.erase u := fun v hv => by
      obtain ⟨_, _, hv⟩ := mem_biUnion.mp hv
      exact mem_erase.mpr ⟨(mem_erase.mp hv).1, (mem_filter.mp (mem_erase.mp hv).2).1⟩
    have hc := card_le_card hsub
    rw [card_biUnion hdisj, sum_congr rfl hd, sum_const, smul_eq_mul, mul_comm,
      card_erase_of_mem hu] at hc
    exact hc
  refine ⟨?_, h2, h3, ?_⟩
  · calc 12 * C.card = ∑ u ∈ U, 3 * (C.filter (fun n => d u n = 0)).card := by rw [← mul_sum, h3]; ring
      _ ≤ ∑ _u ∈ U, (U.card - 1) := sum_le_sum h2
      _ = U.card * (U.card - 1) := by rw [sum_const, smul_eq_mul]
  · have hcs := sq_sum_le_card_mul_sum_sq (s := U) (f := fun u => (C.filter (fun n => d u n = 0)).card)
    rw [h3] at hcs
    calc 16 * C.card ^ 2 = (4 * C.card) ^ 2 := by ring
      _ ≤ _ := hcs
