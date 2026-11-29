import Mathlib

/-!
# OEIS A139394: A024899(n) - A024898(n)

Source: https://oeis.org/A139394

Credit: @max-otc

Claim (Zak Seidov, Nov 12 2008): a(n) > 0 for all n ≥ 1 except n = 1, 2, 3, 6, 24, where a(n) = 0.
Here a(n) is the n-th k with 6k+1 prime (A024899) minus the n-th positive k with 6k-1 prime (A024898), offset 1.
Both are indexed from 1 via Nat.nth at n-1, and the difference is taken in ℤ.
Not stated here: the remark that twin primes explain this (heuristic).
-/

namespace OMA.S_oeis_a139394

/-- A024899(n): the n-th number k such that 6k+1 is prime (offset 1). -/
noncomputable def A024899 (n : ℕ) : ℕ := Nat.nth (fun k => Nat.Prime (6 * k + 1)) (n - 1)

/-- A024898(n): the n-th positive integer k such that 6k-1 is prime (offset 1). -/
noncomputable def A024898 (n : ℕ) : ℕ := Nat.nth (fun k => 0 < k ∧ Nat.Prime (6 * k - 1)) (n - 1)

/-- A139394(n) = A024899(n) - A024898(n), as an integer. -/
noncomputable def a (n : ℕ) : ℤ := (A024899 n : ℤ) - (A024898 n : ℤ)

theorem main : ∀ n : ℕ, 1 ≤ n →
    (n ∈ ({1, 2, 3, 6, 24} : Finset ℕ) → a n = 0) ∧
    (n ∉ ({1, 2, 3, 6, 24} : Finset ℕ) → 0 < a n) := by
  sorry

end OMA.S_oeis_a139394
