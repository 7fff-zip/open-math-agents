import Mathlib

/-!
# OEIS A269746

Name: Maximal number of 1's in an equilateral triangle of 0's and 1's with n points on each side,
the entries being constant on vertical lines, with property that no three 1's form a triangle
with sides parallel to the edges of the triangle.
Offset: 1,2

Comments:
The triangle is oriented with apex at the top and horizontal base.
Label the entries in the top left and right edges with the numbers 1 through 2n-1, and let S
denote the subset of [1..2n-1] where these edges contains 1's. Then the matrix has the
no-subtriangle property iff S contains no three-term arithmetic progression.

Example / Conjecture:
It is a plausible conjecture that any optimal solution S here is also an optimal solution to the
square grid version in A269745, and vice versa. (The square grid being obtained by reflecting the
triangle in its base.)

OEIS A269745: Maximal number of 1's in an n X n {0,1} Toeplitz matrix with property that no four
1's form a square with sides parallel to the edges of the matrix.
Label the entries in the left edge and top row (reading from the bottom left to the top right)
with the numbers 1 through 2n-1, and let S denote the subset of [1..2n-1] where the matrix
contains 1's. Then the matrix has the no-subsquare property iff S contains no three-term
arithmetic progression.
-/

namespace OMA.S_oeis_a269746

/-- The vertical-line / diagonal index `k ∈ {1, ..., 2n - 1}` of grid coordinate `(r, c)` in the
`n × n` square grid (where the equilateral triangle is the upper-left half `r + c < n` and the
square grid is obtained by reflecting the triangle across the antidiagonal `r + c = n - 1`). -/
def diagIdx (n r c : ℕ) : ℕ := c + n - r

/-- A subset `S ⊆ {1, ..., 2n - 1}` of active vertical lines has the no-subtriangle property in
the size-`n` equilateral triangle if no three 1's at `(r, c)`, `(r + d, c)`, `(r, c + d)`
(`d > 0`, `r + c + d < n`) form a triangle with sides parallel to the edges. -/
def HasNoSubtriangle (n : ℕ) (S : Finset ℕ) : Prop :=
  ∀ r c d : ℕ, 0 < d → r + c + d < n →
    ¬(diagIdx n r c ∈ S ∧ diagIdx n (r + d) c ∈ S ∧ diagIdx n r (c + d) ∈ S)

/-- A subset `S ⊆ {1, ..., 2n - 1}` of active diagonals has the no-subsquare property in the
`n × n` Toeplitz matrix if no four 1's at `(r, c)`, `(r + d, c)`, `(r, c + d)`, `(r + d, c + d)`
(`d > 0`, `r + d < n`, `c + d < n`) form an axis-aligned square. -/
def HasNoSubsquare (n : ℕ) (S : Finset ℕ) : Prop :=
  ∀ r c d : ℕ, 0 < d → r + d < n → c + d < n →
    ¬(diagIdx n r c ∈ S ∧ diagIdx n (r + d) c ∈ S ∧
      diagIdx n r (c + d) ∈ S ∧ diagIdx n (r + d) (c + d) ∈ S)

/-- Number of 1's in the size-`n` equilateral triangle determined by `S`. -/
def triOnes (n : ℕ) (S : Finset ℕ) : ℕ :=
  ((Finset.univ : Finset (Fin n × Fin n)).filter
    fun p => p.1.val + p.2.val < n ∧ diagIdx n p.1.val p.2.val ∈ S).card

/-- Number of 1's in the `n × n` Toeplitz matrix determined by `S` (OEIS A269745). -/
def sqOnes (n : ℕ) (S : Finset ℕ) : ℕ :=
  ((Finset.univ : Finset (Fin n × Fin n)).filter
    fun p => diagIdx n p.1.val p.2.val ∈ S).card

/-- `S` is an optimal solution for OEIS A269746 at size `n`. -/
def IsOptTri (n : ℕ) (S : Finset ℕ) : Prop :=
  S ⊆ Finset.Icc 1 (2 * n - 1) ∧ HasNoSubtriangle n S ∧
  ∀ T : Finset ℕ, T ⊆ Finset.Icc 1 (2 * n - 1) → HasNoSubtriangle n T →
    triOnes n T ≤ triOnes n S

/-- `S` is an optimal solution for OEIS A269745 at size `n`. -/
def IsOptSq (n : ℕ) (S : Finset ℕ) : Prop :=
  S ⊆ Finset.Icc 1 (2 * n - 1) ∧ HasNoSubsquare n S ∧
  ∀ T : Finset ℕ, T ⊆ Finset.Icc 1 (2 * n - 1) → HasNoSubsquare n T →
    sqOnes n T ≤ sqOnes n S

/-- Conjecture from OEIS A269746: for every `n ≥ 1`, a subset `S` is an optimal solution for the
equilateral triangle problem (A269746) if and only if it is an optimal solution for the square
grid Toeplitz matrix problem (A269745). -/
theorem main : ∀ n : ℕ, 1 ≤ n → ∀ S : Finset ℕ, IsOptTri n S ↔ IsOptSq n S := by
  sorry

end OMA.S_oeis_a269746
