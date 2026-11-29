import Mathlib

/-!
# OEIS A160218: index at which the n-th prime occurs in A160256

Source: https://oeis.org/A160218
Credit: Sudharsan Rajendiran

A160256 is defined by `b(1) = 1`, `b(2) = 2` and, for `n ≥ 3`, `b(n)` is the smallest positive integer
not occurring earlier in the sequence such that `b(n) * b(n-1) / b(n-2)` is an integer. A160218(n) is
the index at which the `n`-th prime occurs in A160256, or -1 if it never occurs (data 2, 3, 14, 20, 32,
301, 1065; M. F. Hasler, May 2009). The entry states four conjectures about A160256, which we state as
a conjunction:
1. primes occur in A160256 in increasing order;
2. all primes occur in A160256;
3. except for `A160256(4) = 4`, the least positive integer which does not occur in A160256 up to a
   given index is always a prime;
4. `A160256(a(n))` is always the least positive integer which did not occur earlier in A160256.

Conventions: `b(n) * b(n-1) / b(n-2)` is an integer iff `b(n-2) ∣ b(n) * b(n-1)`. `terms k` is the list
`[b(k+2), ..., b(1)]`, newest first, and `b n = (terms n).reverse.getD (n - 1) 0` (offset 1). In
Conjecture 3 the least missing positive integer after the first `N ≥ 1` terms is 4 exactly for `N = 3`
(the exception `A160256(4) = 4`), so it is stated for all `N ≥ 1`, `N ≠ 3`. Conjecture 4 is stated
for every index `i` at which a prime occurs (these are exactly the values `a(n)`). The definitions
reproduce the data of A160256 and A160218 (checked numerically, with Conjectures 1, 3 and 4 holding for
the first 3000 terms).
-/

namespace OMA.S_oeis_a160218

/-- The next term of A160256 given the list of terms so far, newest first. -/
noncomputable def next (l : List ℕ) : ℕ :=
  sInf {m : ℕ | 1 ≤ m ∧ m ∉ l ∧ l.getD 1 0 ∣ m * l.getD 0 0}

/-- `terms k = [b(k+2), ..., b(1)]` (newest first). -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [2, 1]
  | k + 1 => next (terms k) :: terms k

/-- A160256(n), offset 1. -/
noncomputable def b (n : ℕ) : ℕ := (terms n).reverse.getD (n - 1) 0

/-- The least positive integer not among `b(1), ..., b(N)`. -/
noncomputable def mex (N : ℕ) : ℕ := sInf {m : ℕ | 1 ≤ m ∧ ∀ j, 1 ≤ j → j ≤ N → b j ≠ m}

theorem main :
    (∀ i j : ℕ, 1 ≤ i → i < j → (b i).Prime → (b j).Prime → b i < b j) ∧
    (∀ p : ℕ, p.Prime → ∃ i, 1 ≤ i ∧ b i = p) ∧
    (∀ N : ℕ, 1 ≤ N → N ≠ 3 → (mex N).Prime) ∧
    (∀ i : ℕ, 1 ≤ i → (b i).Prime → b i = mex (i - 1)) := by
  sorry

end OMA.S_oeis_a160218
