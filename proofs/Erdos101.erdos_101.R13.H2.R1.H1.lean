import OMAReductions.R_Erdos101_erdos_101_R13_H2_R1

open EuclideanGeometry Finset
open scoped Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R13_H2_R1.H1 := by
  intro P Q h
  let d (p q : ℝ²) := p 0 * q 0 + p 1 * q 1
  have h3 : ∑ p ∈ P, (Q.filter (fun q => d p q = 1)).card = 4 * Q.card := by
    have e := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := P) (t := Q) (fun p q => d p q = 1)
    simp only [bipartiteAbove, bipartiteBelow] at e
    rw [e, sum_congr rfl h]; simp [mul_comm]
  have h2 : ∀ p ∈ P, 3 * (Q.filter (fun q => d p q = 1)).card ≤ P.card - 1 := fun p hp => by
    let Qp := Q.filter (fun q => d p q = 1)
    let S q := (P.filter (fun x => d x q = 1)).erase p
    have hd : ∀ q ∈ Qp, (S q).card = 3 := fun q hq => by
      rw [mem_filter] at hq
      rw [card_erase_of_mem (mem_filter.mpr ⟨hp, hq.2⟩), h q hq.1]
    have hdisj : (Qp : Set ℝ²).PairwiseDisjoint S := fun q hq q' hq' hne =>
      disjoint_left.mpr fun x hx hx' => by
        rw [mem_erase, mem_filter] at hx hx'
        rw [mem_coe, mem_filter] at hq hq'
        exact hne (OMA.R_Erdos101_erdos_101_R13.polar_unique_of_two_pts (Ne.symm hx.1)
          hq.2 hx.2.2 hq'.2 hx'.2.2)
    have hsub : Qp.biUnion S ⊆ P.erase p := fun x hx => by
      obtain ⟨_, _, hx⟩ := mem_biUnion.mp hx
      exact mem_erase.mpr ⟨(mem_erase.mp hx).1, (mem_filter.mp (mem_erase.mp hx).2).1⟩
    have hc := card_le_card hsub
    rw [card_biUnion hdisj, sum_congr rfl hd, card_erase_of_mem hp] at hc
    simpa [mul_comm] using hc
  refine ⟨?_, h2, h3, ?_⟩
  · calc 12 * Q.card = ∑ p ∈ P, 3 * (Q.filter (fun q => d p q = 1)).card := by rw [← mul_sum, h3]; ring
      _ ≤ ∑ _p ∈ P, (P.card - 1) := sum_le_sum h2
      _ = P.card * (P.card - 1) := by simp
  · have hcs := sq_sum_le_card_mul_sum_sq (s := P) (f := fun p => (Q.filter (fun q => d p q = 1)).card)
    rw [h3] at hcs
    calc 16 * Q.card ^ 2 = (4 * Q.card) ^ 2 := by ring
      _ ≤ _ := hcs
