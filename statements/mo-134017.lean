import Mathlib

/-!
# Series of terms following polynomial recurrence relation

Source: https://mathoverflow.net/questions/134017
Credit: @Aryan-Poonacha

The question uses log N and the interval [1,N]. As in the source author's
answer, N ranges over positive integers. The constant may depend on ε.
-/

namespace OMA.S_mo_134017

noncomputable def term (N : ℕ) (ε : ℝ) : ℕ → ℝ
  | 0 => N
  | k + 1 =>
    let x := term N ε k
    x - ε ^ 2 / (2 * N) * x * (x - 1) +
      ε ^ 3 / (6 * (N : ℝ) ^ 2) * x * (x - 1) * (x - 2)

theorem main : ∀ ε : ℝ, 0 < ε → ε < 1 →
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 0 < N →
      Summable (fun k => term N ε k - 1) ∧
      (∑' k, (term N ε k - 1)) ≤ C * N * Real.log N := by
  sorry

end OMA.S_mo_134017
