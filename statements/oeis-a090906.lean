import Mathlib

/-!
# A090906 conjecture: last term of row n is twice the largest prime of row n-1

Source: https://oeis.org/A090906
Credit: @max-otc

Claim: for n > 4, the last term of the n-th row of the triangle is 2p, where p is the largest prime in the (n-1)-th row.
Convention: the triangle is reconstructed from the A090905 title and data, not from an explicit definition. Rows are consecutive blocks of naturals. Row 1 is {1}. Each later row starts right after the previous row and is the shortest block whose product is a multiple of the previous row's product. This reproduces the data 1,2,3,5,9,15,27 of A090905 and the row lengths 1,1,2,4,6,12.
Not stated here: the remark that these primes are the Bertrand primes (vague).
-/

namespace OMA.S_oeis_a090906

/-- Pair (first, last) of each row; index 0 is row 1 = {1}. The next row starts at e+1 and ends at the least m
such that the product of the previous row divides the product of e+1..m. -/
noncomputable def rows : ℕ → ℕ × ℕ
  | 0 => (1, 1)
  | k + 1 =>
    ((rows k).2 + 1,
      sInf {m : ℕ | (rows k).2 + 1 ≤ m ∧
        (∏ i ∈ Finset.Icc (rows k).1 (rows k).2, i) ∣ ∏ i ∈ Finset.Icc ((rows k).2 + 1) m, i})

/-- Largest prime in the row with index k (0 if none). -/
noncomputable def maxPrime (k : ℕ) : ℕ :=
  ((Finset.Icc (rows k).1 (rows k).2).filter Nat.Prime).sup id

theorem main : ∀ n : ℕ, 5 ≤ n → (rows (n - 1)).2 = 2 * maxPrime (n - 2) := by
  sorry

end OMA.S_oeis_a090906
