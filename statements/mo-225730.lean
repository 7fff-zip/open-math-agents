import Mathlib

/-!
# Is F ≥ |G| under the conditions of MathOverflow 225730?

Source: https://mathoverflow.net/questions/225730
Credit: @t1c1

Let `s_1, …, s_n` be real numbers, `ρ` a correlation matrix with `0 ≤ ρ_ij < 1`, and
`Ψ_ij = 1` unless `s_i < 0` and `s_j < 0`, in which case `Ψ_ij = 0`. Put
`F = √((∑ ρ_ij Ψ_ij s_i s_j)⁺)` and `G = ∑ s_i`. Assume `∑ ρ_ij Ψ_ij s_i s_j ≥ 0` and that some pair
`(i, j)` has `s_i < 0`, `s_j < 0` and `ρ_ij > 0`. The question asks whether then `F ≥ |G|`. This
file states that it does.

Conventions: indices are `Fin n`; the sum runs over all ordered pairs `(i, j)`, including `i = j`
(the quadratic form of `ρ` with the entries `Ψ_ij`); a correlation matrix is a real positive
semidefinite matrix with unit diagonal, and `0 ≤ ρ_ij < 1` is required off the diagonal; the pair in
the hypothesis has `i ≠ j` (allowing `i = j` only makes the claim stronger). The question's second
request, the minimal conditions for the inequality, is not stated here.
-/

namespace OMA.S_mo_225730

/-- A correlation matrix whose off-diagonal entries lie in `[0, 1)`: positive semidefinite (in
particular symmetric) with unit diagonal. -/
def IsCorrelation {n : ℕ} (ρ : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ρ.PosSemidef ∧ (∀ i, ρ i i = 1) ∧ ∀ i j, i ≠ j → 0 ≤ ρ i j ∧ ρ i j < 1

/-- `∑ ρ_ij Ψ_ij s_i s_j` over all ordered pairs, with `Ψ_ij = 0` when `s_i < 0` and `s_j < 0` and
`Ψ_ij = 1` otherwise. -/
noncomputable def quadPsi {n : ℕ} (ρ : Matrix (Fin n) (Fin n) ℝ) (s : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, ρ i j * (if s i < 0 ∧ s j < 0 then 0 else 1) * s i * s j

/-- `F = √((∑ ρ_ij Ψ_ij s_i s_j)⁺)`. -/
noncomputable def F {n : ℕ} (ρ : Matrix (Fin n) (Fin n) ℝ) (s : Fin n → ℝ) : ℝ :=
  Real.sqrt (max (quadPsi ρ s) 0)

theorem main : ∀ (n : ℕ) (ρ : Matrix (Fin n) (Fin n) ℝ) (s : Fin n → ℝ),
    IsCorrelation ρ → 0 ≤ quadPsi ρ s →
    (∃ i j, i ≠ j ∧ s i < 0 ∧ s j < 0 ∧ 0 < ρ i j) →
    |∑ i, s i| ≤ F ρ s := by
  sorry

end OMA.S_mo_225730
