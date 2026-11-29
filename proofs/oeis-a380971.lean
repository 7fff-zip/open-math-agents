import OMAStatements.S_oeis_a380971

/-!
# The first A380971 conjecture as stated is false

Take `m = 1`, `k = 0`. The left side is `b 2 = B 2 1`, and the even step of the recurrence gives
`B 2 1 = (wt 1 - 1 + 1) * (B 1 1 + B 1 0) = 1 * (1 + 1) = 2`. On the right side `wt 0 = 0`, so the
first term is `b (2 * (2 ^ 0 - 1)) = b 0 = B 0 0 = 1` and the sum runs over the empty range
`Icc 1 0`. The conjecture would force `2 = 1`.
-/

namespace A380971Disproof

open OMA.S_oeis_a380971

/-- Binary weights of `0`, `1` and `2`. -/
lemma wt_zero : wt 0 = 0 := by simp [wt]

lemma wt_one : wt 1 = 1 := by simp [wt]

lemma wt_two : wt 2 = 1 := by norm_num [wt]

/-- The values of `B` needed for `b 0` and `b 2`. -/
lemma B_zero_zero : B 0 0 = 1 := by rw [B]; simp

lemma B_zero_one : B 0 1 = 0 := by rw [B]; simp

lemma B_one_zero : B 1 0 = 1 := by rw [B]; simp

lemma B_one_one : B 1 1 = 1 := by rw [B]; simp [B_zero_zero, B_zero_one]

lemma B_two_one : B 2 1 = 2 := by
  rw [B]; norm_num [B_one_zero, B_one_one, wt_one]

/-- The left side of the first conjecture at `m = 1`, `k = 0` is `b 2 = 2`. -/
lemma lhs_val : b (2 ^ 1 * (2 * 0 + 1)) = 2 := by
  norm_num [b, wt_two, B_two_one]

/-- The right side at `m = 1`, `k = 0` is `b 0 = 1`, since the sum over `Icc 1 0` is empty. -/
lemma rhs_val : firstRHS 1 0 = 1 := by
  simp [firstRHS, wt_zero, b, B_zero_zero]

end A380971Disproof

open A380971Disproof in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a380971.main) := by
  intro h
  have h1 := h.1 1 0
  rw [lhs_val, rhs_val] at h1
  norm_num at h1
