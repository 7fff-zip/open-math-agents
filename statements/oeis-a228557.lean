import Mathlib

/-!
# OEIS A228557: determinant of the twin-prime indicator matrix

Source: https://oeis.org/A228557
Credit: Sudharsan Rajendiran

A228557(n) is the determinant of the n X n matrix whose (i,j)-entry is 1 or 0 according as
i + j and i + j + 2 are twin primes or not. Zhi-Wei Sun conjectured, for every positive even d,
that the 2n X 2n determinant with (i,j)-entry 1 or 0 according as i + j and i + j + d are both
prime or not is nonzero for large n. We state the case d = 2 of this sequence: a(2n) /= 0 for all
sufficiently large n. (For odd n, a(n) = 0.)

Conventions: rows and columns are indexed by i, j in 1..n, encoded as `Fin n` with value
`i.val + 1`; the determinant is taken over ℤ.
-/

namespace OMA.S_oeis_a228557

/-- The n X n matrix with (i,j)-entry 1 if i + j and i + j + 2 are both prime, else 0
(indices i, j in 1..n). -/
def M (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  fun i j => if ((i.val + 1) + (j.val + 1)).Prime ∧ ((i.val + 1) + (j.val + 1) + 2).Prime
    then 1 else 0

/-- A228557(n): the determinant of `M n`. -/
noncomputable def a (n : ℕ) : ℤ := (M n).det

theorem main : ∃ N : ℕ, ∀ n : ℕ, N ≤ n → a (2 * n) ≠ 0 := by
  sorry

end OMA.S_oeis_a228557
