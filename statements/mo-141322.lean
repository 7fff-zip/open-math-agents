import Mathlib

/-!
# Characteristic polynomial of the tridiagonal matrix with off-diagonals a, a^2, a^2, ...

The question asks for the eigenvalues, as a function of n, of the n x n real symmetric
tridiagonal matrix with zero diagonal, first off-diagonal entry a and all
other off-diagonal entries a^2. The matrix `M n a` below has entry `a` at
positions (0,1),(1,0), entry `a^2` at the other positions (i,i+1),(i+1,i), and zero
elsewhere. This file formalizes the small cases n = 3 and n = 4: the
characteristic determinants det(x I - M) equal x^3 - (a^2 + a^4) x and
x^4 - (a^2 + 2 a^4) x^2 + a^6 respectively. The general-n eigenvalue formula
asked for is not formalized.

Source: https://mathoverflow.net/questions/141322
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_141322

/-- off-diagonal weight between positions `k` and `k+1` -/
def w (a : ℝ) (k : ℕ) : ℝ := if k = 0 then a else a ^ 2

/-- the n x n tridiagonal matrix with zero diagonal -/
def M (n : ℕ) (a : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j =>
    if (j : ℕ) = (i : ℕ) + 1 then w a i
    else if (i : ℕ) = (j : ℕ) + 1 then w a j
    else 0

theorem main : ∀ a x : ℝ,
    (Matrix.scalar (Fin 3) x - M 3 a).det = x ^ 3 - (a ^ 2 + a ^ 4) * x ∧
    (Matrix.scalar (Fin 4) x - M 4 a).det = x ^ 4 - (a ^ 2 + 2 * a ^ 4) * x ^ 2 + a ^ 6 := by sorry

end OMA.S_mo_141322
