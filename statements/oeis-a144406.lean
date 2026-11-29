import Mathlib

/-!
# OEIS A144406

Name: Rectangular array A read by upward antidiagonals: entry A(n,k) in row n and column k
gives the number of compositions of k in which no part exceeds n, n>=1, k>=0.
Offset: 1,9
Data (upward antidiagonals):
1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 2, 3, 1, 1, 1, 2, 4, 5, 1, 1, 1, 2, 4, 7, 8, 1, ...

Comment (L. Edson Jeffery, Dec 26 2013):
Conjecture: Since the array row sequences successively tend to A000079, the absolute values
of nonzero differences between two successive row sequences tend to
A045623 = {1, 2, 5, 12, 28, 64, 144, 320, 704, 1536, ...}, as row index -> infinity.
(Note: row `n` and row `n+1` agree for `k ≤ n`, so the nonzero differences begin at
`k = n + 1` and at offset `j ≥ 0` are `A(n + 1, n + 1 + j) - A(n, n + 1 + j)`.)

OEIS A045623: Number of 1's in all compositions of `j + 1`
(0, 1, 2, 3, 4, ... -> 1, 2, 5, 12, 28, 64, 144, 320, 704, 1536, ...).
-/

namespace OMA.S_oeis_a144406

/-- The finite set of all compositions of `k` (lists of positive integers summing to `k`)
in which no part exceeds `n`. -/
def boundedComps (n : ℕ) : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | k + 1 =>
    (Finset.Icc 1 (min n (k + 1))).biUnion fun p =>
      if _ : 1 ≤ p then (boundedComps n (k + 1 - p)).image (p :: ·) else ∅
termination_by k => k
decreasing_by omega

/-- Entry `A(n, k)` of the OEIS A144406 rectangular array: number of compositions of `k`
in which no part exceeds `n`. -/
def a144406Array (n k : ℕ) : ℕ :=
  (boundedComps n k).card

/-- OEIS A045623(j): total number of `1`'s appearing across all compositions of `j + 1`. -/
def a045623 (j : ℕ) : ℕ :=
  ∑ l ∈ boundedComps (j + 1) (j + 1), l.count 1

/-- L. Edson Jeffery's conjecture (OEIS A144406):
1. For `n ≥ 1` and `k ≤ n`, consecutive rows agree (`A(n + 1, k) = A(n, k)`).
2. For every `j : ℕ`, the `j`-th nonzero difference `A(n + 1, n + 1 + j) - A(n, n + 1 + j)`
   between rows `n + 1` and `n` eventually stabilizes to (hence tends to) `A045623(j)`,
   specifically for all `n ≥ max 1 j` (and in particular `Filter.Tendsto`). -/
theorem main :
    (∀ n k : ℕ, 1 ≤ n → k ≤ n → a144406Array (n + 1) k = a144406Array n k) ∧
    (∀ j : ℕ, ∀ n : ℕ, 1 ≤ n → j ≤ n →
      a144406Array (n + 1) (n + 1 + j) - a144406Array n (n + 1 + j) = a045623 j) ∧
    (∀ j : ℕ,
      Filter.Tendsto
        (fun n => ((a144406Array (n + 1) (n + 1 + j) : ℤ) - (a144406Array n (n + 1 + j) : ℤ)).natAbs)
        Filter.atTop (nhds (a045623 j))) := by
  sorry

end OMA.S_oeis_a144406
