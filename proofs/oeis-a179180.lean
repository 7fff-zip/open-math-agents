import OMAStatements.S_oeis_a179180
import Mathlib

/-!
The partial sum over `range (n + 1)` includes the term `k = 0`, which contributes
`(Nat.zeckendorf 0).length = 0`. Removing it and shifting the index leaves the sum over `Icc 1 n`.
-/

open OMA.S_oeis_a179180 in
theorem OMA.solution : type_of% @OMA.S_oeis_a179180.main := by
  intro n
  unfold a b
  rw [Finset.sum_range_succ', Nat.zeckendorf_zero, List.length_nil, add_zero]
  rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  exact Finset.sum_congr rfl fun i _ => by rw [add_comm]
