import Mathlib

/-!
# A262332: binary arrays whose rows and columns are multiples of 3

Source: https://oeis.org/A262332 (R. H. Hardin, Sep 18 2015; empirical recurrences in the formula
section)

T(n,k) is the number of (n+1) X (k+1) 0..1 arrays in which every row and every column, read as a
binary number with the top and left entries being the most significant bits, is divisible by 3
(offsets n >= 1, k >= 1). The formula section states empirical recurrences for the columns:
k=1: a(n) = 2*a(n-1) + a(n-2) - 2*a(n-3);
k=2: a(n) = 3*a(n-1) + 3*a(n-2) - 9*a(n-3);
k=3: a(n) = 6*a(n-1) + 9*a(n-2) - 54*a(n-3);
where a(n) = T(n,k).

Formalization notes:
* An array is a map `A : Fin (n + 1) → Fin (k + 1) → Bool` (row index first); `true` is 1.
* Row i read as a binary number is `rowVal k (A i)`: entry j has weight 2^(k-j). Column j read as
  a binary number is `colVal n k A j`: entry i has weight 2^(n-i).
* The recurrences for k = 4, ..., 7 are only described by their order in the entry (no
  coefficients are given), so `main` states the three explicit recurrences, each for all n >= 4,
  so that every index involved is at least the offset 1.
-/

namespace OMA.S_oeis_a262332

/-- A row of length `k + 1` read as a binary number, most significant bit first. -/
def rowVal (k : ℕ) (x : Fin (k + 1) → Bool) : ℕ :=
  ∑ j : Fin (k + 1), if x j then 2 ^ (k - j.val) else 0

/-- Column `j` of an `(n + 1) X (k + 1)` array read as a binary number, top bit first. -/
def colVal (n k : ℕ) (A : Fin (n + 1) → Fin (k + 1) → Bool) (j : Fin (k + 1)) : ℕ :=
  ∑ i : Fin (n + 1), if A i j then 2 ^ (n - i.val) else 0

/-- A262332: T(n,k), the number of (n+1) X (k+1) binary arrays with every row and every column
divisible by 3. -/
def T (n k : ℕ) : ℕ :=
  (Finset.univ.filter (fun A : Fin (n + 1) → Fin (k + 1) → Bool =>
    (∀ i, rowVal k (A i) % 3 = 0) ∧ ∀ j, colVal n k A j % 3 = 0)).card

/-- Hardin's empirical recurrences for the columns k = 1, 2, 3. -/
theorem main : ∀ n : ℕ, 4 ≤ n →
    (T n 1 : ℤ) = 2 * T (n - 1) 1 + T (n - 2) 1 - 2 * T (n - 3) 1 ∧
    (T n 2 : ℤ) = 3 * T (n - 1) 2 + 3 * T (n - 2) 2 - 9 * T (n - 3) 2 ∧
    (T n 3 : ℤ) = 6 * T (n - 1) 3 + 9 * T (n - 2) 3 - 54 * T (n - 3) 3 := by
  sorry

end OMA.S_oeis_a262332
