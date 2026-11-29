import Mathlib

/-!
# OEIS A127824: numbers with total stopping time n in the Collatz iteration

Source: https://oeis.org/A127824
Credit: Sudharsan Rajendiran

Row n of the triangle A127824 is the sorted list T(n,1) < ... < T(n,k_n) of all positive integers
whose total stopping time in the Collatz (3x+1) iteration is n. The entry conjectures that the rows
consist of clusters; precisely, the highest cluster is 2^n, and the second highest cluster consists
of the numbers T(n, k_n - r) = 4^(r-1) * t(n - 2r + 2) for 1 ≤ r ≤ (n-3)/2, where
t(k) = (2^k - (-1)^k - 3)/6. We state this precise part: for all n and r with 1 ≤ r and
2r ≤ n - 3, the number x = 4^(r-1) * t(n-2r+2) lies in row n and exactly r elements of row n are
larger than x (so x = T(n, k_n - r)).

Conventions: the Collatz map is m ↦ m/2 for even m and m ↦ 3m+1 for odd m; m ≥ 1 has total
stopping time n if the n-th iterate is 1 and no earlier iterate is 1 (so 1 has stopping time 0).
t(k) is computed in ℤ (the division by 6 is exact).
-/

namespace OMA.S_oeis_a127824

/-- The Collatz map. -/
def collatz (m : ℕ) : ℕ := if m % 2 = 0 then m / 2 else 3 * m + 1

/-- m belongs to row n: m ≥ 1 has total stopping time n. -/
def InRow (n m : ℕ) : Prop :=
  1 ≤ m ∧ collatz^[n] m = 1 ∧ ∀ j < n, collatz^[j] m ≠ 1

/-- t(k) = (2^k - (-1)^k - 3)/6. -/
def t (k : ℕ) : ℤ := (2 ^ k - (-1) ^ k - 3) / 6

/-- Conjecture: T(n, k_n - r) = 4^(r-1) t(n-2r+2) for 1 ≤ r ≤ (n-3)/2. -/
theorem main : ∀ n r : ℕ, 1 ≤ r → 2 * r + 3 ≤ n →
    ∃ x : ℕ, (x : ℤ) = 4 ^ (r - 1) * t (n - 2 * r + 2) ∧ InRow n x ∧
      {m : ℕ | InRow n m ∧ x < m}.ncard = r := by
  sorry

end OMA.S_oeis_a127824
