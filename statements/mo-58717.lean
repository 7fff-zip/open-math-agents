import Mathlib

/-!
# Symmetric polynomials generating squares

Source: https://mathoverflow.net/questions/58717
Credit: Sudharsan Rajendiran

The question asks: for some `n > 4`, are there symmetric polynomials `S_1`, `S_2` in
`ℚ[x_1, ..., x_n]` such that `S_1 + x_1 S_2` is a square in `ℚ[x_1, ..., x_n]`? The asker has
constructions for `n <= 4` and suspects that none exist for `n > 4`. We state the suspected negative
answer.

Conventions: the excluded trivial case is `S_2 = 0` (then any square of a symmetric polynomial
works); so the statement is that for `n > 4` there are no symmetric `S_1`, `S_2` with `S_2 ≠ 0` and
`S_1 + x_1 S_2` a square. Variables are indexed by `Fin n`, with `x_1` being `X 0`; symmetric means
`MvPolynomial.IsSymmetric`; a square is `IsSquare` in `MvPolynomial (Fin n) ℚ`.
-/

namespace OMA.S_mo_58717

/-- `S_1 + x_1 S_2` is a square for symmetric `S_1`, `S_2` with `S_2` nonzero. -/
def Generates (n : ℕ) (h : 0 < n) (S₁ S₂ : MvPolynomial (Fin n) ℚ) : Prop :=
  S₁.IsSymmetric ∧ S₂.IsSymmetric ∧ S₂ ≠ 0 ∧
    IsSquare (S₁ + MvPolynomial.X ⟨0, h⟩ * S₂)

theorem main :
    ∀ (n : ℕ) (h : 4 < n), ¬ ∃ S₁ S₂ : MvPolynomial (Fin n) ℚ, Generates n (by omega) S₁ S₂ := by
  sorry

end OMA.S_mo_58717
