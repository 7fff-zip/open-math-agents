import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Rat.Defs

/-!
# The inverse of the matrix `(i ^ j)` for `0 ≤ i, j ≤ n`

Source: https://mathoverflow.net/questions/456311

For `n ∈ ℕ` let `M_{n+1}` be the `(n+1) × (n+1)` integer matrix whose entry in row `i` and
column `j` (indices `0, …, n`) is `i ^ j` (with `0 ^ 0 = 1`). What is the inverse `M_{n+1}⁻¹`?

The answer: `M_{n+1}` is the Vandermonde matrix of the nodes `0, 1, …, n`, and its inverse has
entry
`(M_{n+1}⁻¹)_{i,j} = (-1)^(n-j) / (j! (n-j)!) · [x^i] ∏_{0 ≤ m ≤ n, m ≠ j} (x - m)`,
the coefficient of `x^i` in the `j`-th Lagrange basis polynomial of the nodes `0, 1, …, n`.
-/

namespace OMA.S_mo_456311

open Polynomial

/-- The matrix `M_{n+1} = (i ^ j)_{0 ≤ i, j ≤ n}` over `ℚ`. -/
def M (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ :=
  Matrix.of fun i j => ((i : ℕ) : ℚ) ^ (j : ℕ)

theorem main :
    ∀ n : ℕ, ∀ i j : Fin (n + 1),
      (M n)⁻¹ i j =
        (-1 : ℚ) ^ (n - (j : ℕ)) / (((j : ℕ).factorial : ℚ) * ((n - (j : ℕ)).factorial : ℚ)) *
          (∏ m ∈ (Finset.range (n + 1)).erase (j : ℕ), (X - C (m : ℚ))).coeff (i : ℕ) := by
  sorry

end OMA.S_mo_456311
