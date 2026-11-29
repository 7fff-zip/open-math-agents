import Mathlib

/-!
# A268317: Irregular triangle read by rows: T(n,k) gives the columns sum in the table Fib(n+1) X Fib(n), where k = 1..Fib(n), and 1's are assigned to cells on the longest diagonal path.

Source: https://oeis.org/A268317 (companion entry: https://oeis.org/A268318)

Formalizes the conjectures (iii) and (iv) recorded in the COMMENT section of OEIS A268317
(entry by Kival Ngaokrajang, Feb 01 2016; the same comment appears in A268318):

  The present case of the Fib(n+1) X Fib(n) table has the following properties:
  (i) Columns sum create the present irregular triangle.
  (ii) Rows sum create the irregular triangle A268318.
  (iii) The row sum of each of these irregular triangles is conjectured to be A000071.
  (iv) The first differences of the sequence of half of the voids (0's) are conjectured to
  give A191797.

Formalization notes.
* The table for row n has Fib(n+1) rows and Fib(n) columns: it is the rectangle
  [0, Fib(n)] x [0, Fib(n+1)] in the plane, cut into unit cells. The cell in column i and
  row j (both counted from 0) is the unit square [i, i+1] x [j, j+1]. The longest diagonal
  path is the diagonal of the rectangle, from the corner (0, 0) to the corner
  (Fib(n), Fib(n+1)), i.e. the line Fib(n) * y = Fib(n+1) * x. A cell gets a 1 when its
  interior meets this diagonal (`OnDiagonal`, `cell`), and 0 otherwise (a void).
  With this reading the column sums reproduce all listed terms of A268317 and the row sums
  reproduce all listed terms of A268318 (checked numerically; e.g. row 4 of A268317,
  table 5 X 3, is 2, 3, 2, and row 5, table 8 X 5, is 2, 3, 2, 3, 2).
* `T n k` (k = 1..Fib(n)) is the sum of column k (cell column k - 1), i.e. A268317, and
  `R n k` (k = 1..Fib(n+1)) is the sum of table row k (cell row k - 1), i.e. A268318.
  Both entries have offset 0. For n = 0 the table is 1 X 0 and has no cells; the data
  of both entries lists the single value 0 for that row, whose sum 0 agrees with the
  empty sum used here.
* A000071 is a(n) = Fib(n) - 1 (offset 1, data 0, 0, 1, 2, 4, 7, 12, ...). The row sums of
  either triangle for n = 0, 1, 2, ... are 0, 1, 2, 4, 7, 12, ..., which is A000071 read from
  its index 2 on; so (iii) is stated as: the sum of row n equals A000071(n + 2), for every
  n >= 0, for both triangles.
* The voids of the table for n are its cells holding 0 (`voids n`). Half of the voids is
  voids(n) / 2 (taken in the rationals, so no rounding is involved). A191797 is
  a(n) = binomial(Fib(n), 2) (offset 0, data 0, 0, 0, 1, 3, 10, 28, ...). The first
  differences voids(n+1)/2 - voids(n)/2 for n = 0, 1, 2, ... are 0, 0, 1, 3, 10, 28, ...,
  which is A191797 read from its index 1 on (the sequences agree after its initial 0); so
  (iv) is stated as: voids(n+1)/2 - voids(n)/2 = A191797(n + 1) for every n >= 0.
-/

namespace OMA.S_oeis_a268317

/-- The cell in column `i` and row `j` (from 0) of the Fib(n+1) X Fib(n) table, i.e. the
unit square [i, i+1] x [j, j+1], lies on the diagonal path: its interior contains a point
(x, y) of the diagonal Fib(n) * y = Fib(n+1) * x from (0, 0) to (Fib(n), Fib(n+1)). -/
def OnDiagonal (n i j : ℕ) : Prop :=
  ∃ x y : ℝ, (i : ℝ) < x ∧ x < i + 1 ∧ (j : ℝ) < y ∧ y < j + 1 ∧
    (Nat.fib n : ℝ) * y = (Nat.fib (n + 1) : ℝ) * x

open Classical in
/-- The entry of the table: 1 on the diagonal path, 0 elsewhere. -/
noncomputable def cell (n i j : ℕ) : ℕ := if OnDiagonal n i j then 1 else 0

/-- A268317: T(n, k) is the sum of the k-th column (k = 1..Fib(n)) of the table. -/
noncomputable def T (n k : ℕ) : ℕ := ∑ j ∈ Finset.range (Nat.fib (n + 1)), cell n (k - 1) j

/-- A268318: R(n, k) is the sum of the k-th row (k = 1..Fib(n+1)) of the table. -/
noncomputable def R (n k : ℕ) : ℕ := ∑ i ∈ Finset.range (Nat.fib n), cell n i (k - 1)

/-- The number of voids (cells holding 0) of the Fib(n+1) X Fib(n) table. -/
noncomputable def voids (n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (Nat.fib n), ∑ j ∈ Finset.range (Nat.fib (n + 1)), (1 - cell n i j)

/-- A000071: a(m) = Fib(m) - 1. -/
def A000071 (m : ℕ) : ℕ := Nat.fib m - 1

/-- A191797: a(m) = binomial(Fib(m), 2). -/
def A191797 (m : ℕ) : ℕ := (Nat.fib m).choose 2

/-- (iii) the row sums of both triangles A268317 and A268318 are A000071 (shifted by 2), and
(iv) the first differences of half the number of voids are A191797 (shifted by 1). -/
theorem main :
    (∀ n : ℕ, ∑ k ∈ Finset.Icc 1 (Nat.fib n), T n k = A000071 (n + 2)) ∧
    (∀ n : ℕ, ∑ k ∈ Finset.Icc 1 (Nat.fib (n + 1)), R n k = A000071 (n + 2)) ∧
    (∀ n : ℕ, (voids (n + 1) : ℚ) / 2 - (voids n : ℚ) / 2 = (A191797 (n + 1) : ℚ)) := by
  sorry

end OMA.S_oeis_a268317
