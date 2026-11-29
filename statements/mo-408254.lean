import Mathlib

/-!
# MathOverflow 408254: rank of a matrix from cobordism computations

Source: https://mathoverflow.net/questions/408254
Credit: Sudharsan Rajendiran

Consider the matrix `A^m = (A^m_{ij})` with rows `i = 6, ..., m` and columns `j = 0, ..., ⌊m/2⌋`,
`A^m_{ij} = ∑_{n=0}^{⌊i/2⌋} 2^{m-n} i^n C(j, n) C(m - 2j, i - (j + n))`.
Question: for `m ≥ 13`, does this matrix have full rank `⌊m/2⌋ + 1`? (Verified by computer for
`m ≤ 500`.) We state the affirmative answer.

Conventions: the matrix is over `ℚ`, rows indexed by `r : Fin (m - 5)` standing for `i = r + 6`,
columns by `j : Fin (m / 2 + 1)`. The binomial coefficient `C(m - 2j, i - (j + n))` is `0` when
`i < j + n` (made explicit, since natural-number subtraction would truncate); `m - 2j ≥ 0` and
`m - n ≥ 0` hold in the stated ranges. Rank is `Matrix.rank`.
-/

namespace OMA.S_mo_408254

/-- The entry `A^m_{ij}`. -/
def entry (m i j : ℕ) : ℚ :=
  ∑ n ∈ Finset.range (i / 2 + 1),
    (2 : ℚ) ^ (m - n) * (i : ℚ) ^ n * (Nat.choose j n : ℚ) *
      (if j + n ≤ i then (Nat.choose (m - 2 * j) (i - (j + n)) : ℚ) else 0)

/-- The matrix `A^m`, rows `i = 6, ..., m`, columns `j = 0, ..., ⌊m/2⌋`. -/
def A (m : ℕ) : Matrix (Fin (m - 5)) (Fin (m / 2 + 1)) ℚ :=
  fun r j => entry m (r.val + 6) j.val

theorem main : ∀ m : ℕ, 13 ≤ m → (A m).rank = m / 2 + 1 := by
  sorry

end OMA.S_mo_408254
