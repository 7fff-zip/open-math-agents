import Mathlib

/-!
# Orthogonal Cauchy-like matrices with rational entries

Source: https://mathoverflow.net/questions/368401
Credit: Sudharsan Rajendiran

A Cauchy-like matrix is `C i j = r i * s j / (x i - y j)` for vectors `x, y, r, s`. Real orthogonal
Cauchy-like matrices (`C * C.transpose = 1`) exist for every size. The question asks whether, for every `n`,
there is an `n × n` orthogonal Cauchy-like matrix with all of `x, y, r, s` rational. The question
does not conjecture an answer; the only answer constructs a rational example for `n = 2`
(giving the matrix with rows `(4/5, -3/5)` and `(3/5, 4/5)`), suggesting yes. We state the
affirmative answer.

Conventions: vectors are `Fin n → ℚ`; we require `x i ≠ y j` for all `i, j` so that every entry is a
genuine quotient.
-/

namespace OMA.S_mo_368401

/-- The Cauchy-like matrix with entries `r i * s j / (x i - y j)`. -/
def cauchyLike {n : ℕ} (x y r s : Fin n → ℚ) : Matrix (Fin n) (Fin n) ℚ :=
  Matrix.of fun i j => r i * s j / (x i - y j)

theorem main :
    ∀ n : ℕ, ∃ x y r s : Fin n → ℚ, (∀ i j, x i ≠ y j) ∧
      cauchyLike x y r s * (cauchyLike x y r s).transpose = 1 := by
  sorry

end OMA.S_mo_368401
