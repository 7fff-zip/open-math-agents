import Mathlib

/-!
# OEIS A279212: array filled by antidiagonals with sums of visible earlier cells

Source: https://oeis.org/A279212
Credit: Sudharsan Rajendiran

Fill an array by antidiagonals upwards; in the top left cell enter a(0) = 1; thereafter, in each
cell, enter the sum of the entries of those earlier cells that can be seen from that cell (on the
same row, column, diagonal, or antidiagonal). Peter Kagey conjectured (Mar 28 2020) that every
column has a finite number of odd entries, and every row and diagonal have an infinite number of
odd entries (the column part has since been proved by Alec Jones). We state the conjunction of
these claims. (The separate conjecture of Hartmut F. W. Hoft about repeated values is not part of
this statement.)

Conventions: T i j is the entry in row i, column j (i, j ≥ 0), following the recurrence of
Hartmut F. W. Hoft in the entry: T(0,0) = 1 and T(i,j) = Sum_{k<i} T(k,j) + Sum_{k<j} T(i,k)
+ Sum_{k<j} T(i+j-k,k) + Sum_{k<min(i,j)} T(i-k-1,j-k-1). Cell (i,j) is the cell number
(i+j)(i+j+1)/2 + j in the filling order and every cell used in the recurrence comes earlier, so
the recursion is run with that much fuel (`Tf`). A column is {T i j : i} for fixed j, a row is
{T i j : j} for fixed i, and the diagonals are {T k (k+d) : k} and {T (k+d) k : k} for d ≥ 0.
-/

namespace OMA.S_oeis_a279212

/-- The recurrence with fuel `f` (enough fuel gives the true value). -/
def Tf : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | f + 1, i, j =>
    if i = 0 ∧ j = 0 then 1
    else (∑ k ∈ Finset.range i, Tf f k j) + (∑ k ∈ Finset.range j, Tf f i k)
      + (∑ k ∈ Finset.range j, Tf f (i + j - k) k)
      + (∑ k ∈ Finset.range (min i j), Tf f (i - k - 1) (j - k - 1))

/-- T(i,j): the entry in row i and column j of the A279212 array. -/
def T (i j : ℕ) : ℕ :=
  Tf ((i + j) * (i + j + 1) / 2 + j + 1) i j

theorem main :
    (∀ j : ℕ, Set.Finite {i : ℕ | Odd (T i j)}) ∧
      (∀ i : ℕ, Set.Infinite {j : ℕ | Odd (T i j)}) ∧
      (∀ d : ℕ, Set.Infinite {k : ℕ | Odd (T k (k + d))} ∧
        Set.Infinite {k : ℕ | Odd (T (k + d) k)}) := by
  sorry

end OMA.S_oeis_a279212
