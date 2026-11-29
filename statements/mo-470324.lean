import Mathlib

/-!
# Chapman's determinant conjecture for Legendre symbols with p ≡ 3 (mod 4)

Source: https://mathoverflow.net/questions/470324
Credit: Sudharsan Rajendiran

The question (Zhi-Wei Sun) recalls that in 2003 Robin Chapman conjectured that for any prime
`p > 3` with `p ≡ 3 (mod 4)`, `det[((i - j)/p)]_{1 ≤ i, j ≤ (p-3)/2} = 1`, where `(·/p)` is the
Legendre symbol. We state this conjecture.

Conventions: the matrix is indexed by `Fin ((p - 3) / 2)`; index `i` stands for `i + 1`, which does not
change the differences `i - j`. The Legendre symbol is Mathlib's `legendreSym p`, with value `0` at
multiples of `p`; the determinant is taken over `ℤ`.
-/

namespace OMA.S_mo_470324

/-- The matrix `[((i - j)/p)]` for `1 ≤ i, j ≤ (p-3)/2`. -/
def chapmanMatrix (p : ℕ) [Fact p.Prime] : Matrix (Fin ((p - 3) / 2)) (Fin ((p - 3) / 2)) ℤ :=
  Matrix.of fun i j => legendreSym p ((i : ℤ) - (j : ℤ))

theorem main :
    ∀ (p : ℕ) [Fact p.Prime], 3 < p → p % 4 = 3 → (chapmanMatrix p).det = 1 := by
  sorry

end OMA.S_mo_470324
