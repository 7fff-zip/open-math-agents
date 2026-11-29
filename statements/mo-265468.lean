import Mathlib

/-!
# Rank of a matrix with unit diagonal and A_ij A_ji = 0, (A^2)_ji A_ij = 0

Source: https://mathoverflow.net/questions/265468
Credit: Sudharsan Rajendiran

The question (down-to-earth form): suppose that `A` is a square matrix of order `n` with each
element on the main diagonal equal to `1`. Given that for any `1 ≤ i, j ≤ n` with `i ≠ j` and
`A_{ij} ≠ 0` we have `A_{ji} = 0` and also `(A^2)_{ji} = 0`, does it follow that
`rk(A) ≥ n^{2/3}`? We state the affirmative answer.

Conventions: `A` is a real matrix indexed by `Fin n` (the asker's matrices have entries in
`{0, ±1}`, which is a special case), and the rank is `Matrix.rank` over `ℝ`. The inequality
`rk(A) ≥ n^{2/3}` is stated in the equivalent form `n^2 ≤ rk(A)^3` in `ℕ`.
-/

namespace OMA.S_mo_265468

/-- The hypothesis of the question on `A`. -/
def Admissible {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ i, A i i = 1) ∧ ∀ i j, i ≠ j → A i j ≠ 0 → A j i = 0 ∧ (A * A) j i = 0

theorem main :
    ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ), Admissible A → n ^ 2 ≤ A.rank ^ 3 := by
  sorry

end OMA.S_mo_265468
