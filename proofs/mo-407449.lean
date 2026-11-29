import OMAStatements.S_mo_407449
import Mathlib

/-! Cauchy–Schwarz on each row (entries are 0 or 1), then swap the sums: the weight of `x j ^ 2`
is `∑ k ∑ i, A i k * A i j`, at most `n` for `k = j` and at most `1` for each `k ≠ j`. -/

theorem OMA.solution : type_of% @OMA.S_mo_407449.main := by
  intro n A binary _ overlap x
  have e (i j) : A i j * A i j = A i j := by rcases binary i j with h|h <;> simp [h]
  have coeff (j : Fin n) : ∑ i, (∑ k, A i k) * A i j ≤ 2 * (n : ℝ) - 1 := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    calc _ ≤ ∑ k : Fin n, ((if k = j then (n : ℝ) - 1 else 0) + 1) := Finset.sum_le_sum fun k _ => by
          by_cases h : k = j
          · subst h
            simpa [e] using Finset.sum_le_card_nsmul Finset.univ _ 1 fun i _ =>
              (by rcases binary i k with h|h <;> simp [h] : A i k ≤ 1)
          · simpa [h] using overlap k j h
      _ = _ := by simp [Finset.sum_add_distrib]; ring
  calc _ ≤ ∑ i, (∑ k, A i k) * ∑ j, A i j * x j ^ 2 := Finset.sum_le_sum fun i _ => by
        simpa only [← mul_assoc, mul_pow, sq (A _ _), e] using
          Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (A i) (fun j => A i j * x j)
    _ = ∑ j, (∑ i, (∑ k, A i k) * A i j) * x j ^ 2 := by
      simp_rw [Finset.mul_sum, Finset.sum_mul, ← mul_assoc]
      exact Finset.sum_comm
    _ ≤ _ := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (coeff j) (sq_nonneg _)
