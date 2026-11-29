import OMAStatements.S_mo_200970
import Mathlib

open OMA.S_mo_200970

open Finset

theorem OMA.solution : type_of% @OMA.S_mo_200970.main := by
  classical
  intro ι _ _ w z hw hsum a b
  let P (i j : ι) := if a+z i ≤ b+z j then w i*w j else 0
  have tw : (∑ i, ∑ j, (P i j + P j i)) = 2*win w z a b := by
    simp only [sum_add_distrib, two_mul, win, P]
    congr 1
    rw [sum_comm]
  have one : (∑ i, ∑ j, w i*w j) = 1 := by
    simp_rw [← mul_sum, hsum, mul_one]; exact hsum
  by_cases h : a ≤ b
  · have bound (i j : ι) : w i*w j ≤ P i j + P j i := by
      dsimp [P]
      split_ifs <;> nlinarith [mul_pos (hw i) (hw j)]
    have H := sum_le_sum (s := (univ : Finset ι)) fun i _ =>
      sum_le_sum (s := (univ : Finset ι)) fun j _ => bound i j
    rw [tw,one] at H
    exact iff_of_true (by linarith) h
  · have bound (i j : ι) : P i j + P j i ≤ w i*w j := by
      dsimp [P]
      split_ifs <;> nlinarith [mul_pos (hw i) (hw j)]
    have strict (i : ι) : (∑ j, (P i j + P j i)) < ∑ j, w i*w j := by
      apply sum_lt_sum (fun j _ => bound i j)
      refine ⟨i, mem_univ _, ?_⟩
      simp [P, h, mul_pos (hw i) (hw i)]
    have H := sum_lt_sum_of_nonempty (univ_nonempty : (univ : Finset ι).Nonempty)
      (fun i _ => strict i)
    rw [tw,one] at H
    exact iff_of_false (by linarith) h
