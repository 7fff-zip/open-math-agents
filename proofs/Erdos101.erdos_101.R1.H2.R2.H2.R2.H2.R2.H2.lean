import OMAReductions.R_Erdos101_erdos_101_R1_H2_R2_H2_R2_H2_R2

/-! Incidence sum and pencil degree cap for Erdős Problem 101 `R1.H2.R2.H2.R2.H2.R2.H2`. -/

open EuclideanGeometry Finset
open scoped BigOperators Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R2_H2_R2_H2_R2.H2 := by
  intro S A hA
  refine ⟨?_, fun p hp => OMA.R_Erdos101_erdos_101_R1.pencil_bound hA hp⟩
  have hbip : ∑ L ∈ A, (S.filter (fun p => p ∈ L)).card =
      ∑ p ∈ S, (A.filter (fun L => p ∈ L)).card :=
    Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun L p => p ∈ L)
  rw [← hbip, Finset.sum_congr rfl (fun L hL => OMA.R_Erdos101_erdos_101_R1.four_points (hA L hL))]
  simp [mul_comm]
