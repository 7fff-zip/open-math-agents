import Mathlib

/-!
# OEIS A195806

Name: Number of triangular of a 5 X 5 X 5 0..n arrays with all rows and diagonals having
the same length having the same sum, with corners zero.
Offset: 1,1
Data (n = 1..20):
16, 105, 496, 1759, 5052, 12469, 27412, 55059, 102952, 181543, 304908, 491563, 765184,
1155567, 1699684, 2442553, 3438468, 4752283, 6460432, 8652429

Formula (Manuel Kauers and Christoph Koutschan, Mar 01 2023):
Conjectured recurrence:
  a(n) - 3*a(n+1) + 2*a(n+2) - a(n+3) + 6*a(n+4) - 5*a(n+5) - 3*a(n+6)
  + 3*a(n+8) + 5*a(n+9) - 6*a(n+10) + a(n+11) - 2*a(n+12) + 3*a(n+13) - a(n+14) = 0.
Conjectured closed form as a quasi-polynomial:
  a(6*n) = 1 + 25*n + 158*n^2 + 650*n^3 + 2275*n^4 + 4680*n^5 + 4680*n^6.
  a(6*n+1) = 16 + 198*n + 1133*n^2 + 3900*n^3 + 8125*n^4 + 9360*n^5 + 4680*n^6.
  a(6*n+2) = 105 + 1087*n + 4922*n^2 + 12350*n^3 + 17875*n^4 + 14040*n^5 + 4680*n^6.
  a(6*n+3) = 496 + 4148*n + 14783*n^2 + 28600*n^3 + 31525*n^4 + 18720*n^5 + 4680*n^6.
  a(6*n+4) = 1759 + 12121*n + 35258*n^2 + 55250*n^3 + 49075*n^4 + 23400*n^5 + 4680*n^6.
  a(6*n+5) = (1+n)^2*(5052 + 19370*n + 28405*n^2 + 18720*n^3 + 4680*n^4).
-/

namespace OMA.S_oeis_a195806

open scoped Classical

/-- The 15 cell positions `(r, c)` with `0 ≤ c ≤ r < 5` in a `5 × 5 × 5` triangular array. -/
abbrev TriPos5 := {p : Fin 5 × Fin 5 // p.2.val ≤ p.1.val}

/-- A `5 × 5 × 5` triangular array with entries in `0..n`. -/
abbrev TriArray5 (n : ℕ) := TriPos5 → Fin (n + 1)

/-- Helper to read cell `(r, c)` of a `5 × 5 × 5` triangular array as a natural number. -/
def cell {n : ℕ} (M : TriArray5 n) (r c : ℕ) (hr : r < 5) (hc : c ≤ r) : ℕ :=
  (M ⟨(⟨r, hr⟩, ⟨c, lt_of_le_of_lt hc hr⟩), hc⟩).val

/-- Sum of the horizontal row of length `L` (`1 ≤ L ≤ 5`). -/
def rowSum {n : ℕ} (M : TriArray5 n) (L : ℕ) (hL1 : 1 ≤ L) (hL5 : L ≤ 5) : ℕ :=
  ∑ i : Fin L, cell M (L - 1) i.val (by omega) (by omega)

/-- Sum of the down-left diagonal (constant column `5 - L`) of length `L` (`1 ≤ L ≤ 5`). -/
def diagLSum {n : ℕ} (M : TriArray5 n) (L : ℕ) (hL1 : 1 ≤ L) (hL5 : L ≤ 5) : ℕ :=
  ∑ i : Fin L, cell M (5 - L + i.val) (5 - L) (by omega) (by omega)

/-- Sum of the down-right diagonal (constant `r - c = 5 - L`) of length `L` (`1 ≤ L ≤ 5`). -/
def diagRSum {n : ℕ} (M : TriArray5 n) (L : ℕ) (hL1 : 1 ≤ L) (hL5 : L ≤ 5) : ℕ :=
  ∑ i : Fin L, cell M (5 - L + i.val) i.val (by omega) (by omega)

/-- Validity predicate for OEIS A195806: the three corners are zero, and for every length
`L ∈ {1, 2, 3, 4, 5}`, the horizontal row, down-left diagonal, and down-right diagonal of
length `L` all have the same sum. -/
def IsValidTri5 {n : ℕ} (M : TriArray5 n) : Prop :=
  cell M 0 0 (by omega) (by omega) = 0 ∧
  cell M 4 0 (by omega) (by omega) = 0 ∧
  cell M 4 4 (by omega) (by omega) = 0 ∧
  (rowSum M 2 (by omega) (by omega) = diagLSum M 2 (by omega) (by omega) ∧
   rowSum M 2 (by omega) (by omega) = diagRSum M 2 (by omega) (by omega)) ∧
  (rowSum M 3 (by omega) (by omega) = diagLSum M 3 (by omega) (by omega) ∧
   rowSum M 3 (by omega) (by omega) = diagRSum M 3 (by omega) (by omega)) ∧
  (rowSum M 4 (by omega) (by omega) = diagLSum M 4 (by omega) (by omega) ∧
   rowSum M 4 (by omega) (by omega) = diagRSum M 4 (by omega) (by omega)) ∧
  (rowSum M 5 (by omega) (by omega) = diagLSum M 5 (by omega) (by omega) ∧
   rowSum M 5 (by omega) (by omega) = diagRSum M 5 (by omega) (by omega))

/-- OEIS A195806: number of valid `5 × 5 × 5` `0..n` triangular arrays with corners zero. -/
noncomputable def a195806 (n : ℕ) : ℕ :=
  Fintype.card {M : TriArray5 n // IsValidTri5 M}

/-- Conjectures of Manuel Kauers and Christoph Koutschan (OEIS A195806): the order-14 linear
recurrence and the six-branch degree-6 quasi-polynomial closed form for `a195806`. -/
theorem main :
    (∀ n : ℕ,
      (a195806 n : ℤ) - 3 * (a195806 (n + 1) : ℤ) + 2 * (a195806 (n + 2) : ℤ)
      - (a195806 (n + 3) : ℤ) + 6 * (a195806 (n + 4) : ℤ) - 5 * (a195806 (n + 5) : ℤ)
      - 3 * (a195806 (n + 6) : ℤ) + 3 * (a195806 (n + 8) : ℤ) + 5 * (a195806 (n + 9) : ℤ)
      - 6 * (a195806 (n + 10) : ℤ) + (a195806 (n + 11) : ℤ) - 2 * (a195806 (n + 12) : ℤ)
      + 3 * (a195806 (n + 13) : ℤ) - (a195806 (n + 14) : ℤ) = 0) ∧
    (∀ n : ℕ,
      a195806 (6 * n) =
        1 + 25 * n + 158 * n ^ 2 + 650 * n ^ 3 + 2275 * n ^ 4 + 4680 * n ^ 5 + 4680 * n ^ 6 ∧
      a195806 (6 * n + 1) =
        16 + 198 * n + 1133 * n ^ 2 + 3900 * n ^ 3 + 8125 * n ^ 4 + 9360 * n ^ 5 + 4680 * n ^ 6 ∧
      a195806 (6 * n + 2) =
        105 + 1087 * n + 4922 * n ^ 2 + 12350 * n ^ 3 + 17875 * n ^ 4 + 14040 * n ^ 5 + 4680 * n ^ 6 ∧
      a195806 (6 * n + 3) =
        496 + 4148 * n + 14783 * n ^ 2 + 28600 * n ^ 3 + 31525 * n ^ 4 + 18720 * n ^ 5 + 4680 * n ^ 6 ∧
      a195806 (6 * n + 4) =
        1759 + 12121 * n + 35258 * n ^ 2 + 55250 * n ^ 3 + 49075 * n ^ 4 + 23400 * n ^ 5 + 4680 * n ^ 6 ∧
      a195806 (6 * n + 5) =
        (1 + n) ^ 2 * (5052 + 19370 * n + 28405 * n ^ 2 + 18720 * n ^ 3 + 4680 * n ^ 4)) := by
  sorry

end OMA.S_oeis_a195806
