import Mathlib

/-!
# Every non-negative integer is the squared operator norm of a 3 × 3 matrix over ℕ

Source: https://mathoverflow.net/questions/314293
Credit: Sudharsan Rajendiran

For `A ∈ M_n(ℕ)` let `‖A‖` be its operator norm, so `‖A‖^2` is the largest eigenvalue of `A^* A`.
The set of values of `‖A‖^2` equals the set of sums of `n` squares for `n ≠ 3`, and strictly
contains it for `n = 3`. The question asks whether `‖A‖^2` covers every non-negative integer for
`A ∈ M_3(ℕ)` (verified for all integers below `3 · 10^6`; the analogue over `M_3(ℤ)` is proved).

Conventions: `A : Matrix (Fin 3) (Fin 3) ℕ`, viewed as a real matrix acting on column vectors.
`‖A‖^2` is the maximum of `‖A x‖^2 = ∑ i, (∑ j, A i j * x j)^2` over real unit vectors `x`
(`∑ i, x i ^ 2 = 1`), which equals the largest eigenvalue of `A^T A`; we state that `m` is this
maximum via `IsGreatest`.
-/

namespace OMA.S_mo_314293

/-- The values `‖A x‖^2` for real unit vectors `x`. -/
def sqNormValues (A : Matrix (Fin 3) (Fin 3) ℕ) : Set ℝ :=
  {r | ∃ x : Fin 3 → ℝ, ∑ i, x i ^ 2 = 1 ∧ r = ∑ i, (∑ j, (A i j : ℝ) * x j) ^ 2}

theorem main :
    ∀ m : ℕ, ∃ A : Matrix (Fin 3) (Fin 3) ℕ, IsGreatest (sqNormValues A) (m : ℝ) := by
  sorry

end OMA.S_mo_314293
