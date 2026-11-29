import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol

/-!
# Chapman's truncated Legendre-symbol determinant

OEIS A372385, first conjecture:
https://oeis.org/A372385

For a prime p = 2n + 1 congruent to 3 modulo 4, with n > 1,
the determinant of the matrix J(i-j | p) on 1 ≤ i,j < n is one.
This follows from the evaluation of the size n - 1 minor in
Yang, Yang and Zhang, Proposition 2.2, Step 2:
https://arxiv.org/abs/2606.22548

Shifting both indices by one leaves their difference unchanged.
-/

namespace OMA.S_oeis_a372385

def a (n : ℕ) : ℤ :=
  (Matrix.of fun i j : Fin (n - 1) => jacobiSym ((i : ℤ) - (j : ℤ)) (2*n+1)).det

theorem main : ∀ n : ℕ, 1 < n → (2*n+1).Prime → (2*n+1) % 4 = 3 → a n = 1 := by
  sorry

end OMA.S_oeis_a372385
