import OMAReductions.R_Erdos101_erdos_101_R1_H1_R3_H2_R1_H2_R2

/-! Pair-counting bound for Erdős Problem 101 `R1.H1.R3.H2.R1.H2.R2.H1`. -/

open EuclideanGeometry Finset
open scoped BigOperators Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R1_H2_R2.H1 := by
  intro S A hA
  have h := OMA.R_Erdos101_erdos_101_R1.pair_bound hA
  simpa [Nat.mul_sub_left_distrib, mul_one] using h
