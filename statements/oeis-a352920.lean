import Mathlib

/-!
# A352920 conjecture: r(k) > k for all k > 4

Source: https://oeis.org/A352920

Credit: @max-otc

Claim: for every i > 4, if 2^i - 1 occurs in A109812 at index n, then
max(p(i), m(i)) > i, where p(i) = A109812(n+1) / 2^i and m(i) = A109812(n-1) / 2^i.
Conventions: A109812 is 1-indexed and A109812(0) = 0. The neighbours of 2^i - 1 are
multiples of 2^i, so the division is exact.
Not stated here: the second conjecture (k/A109812(k) is unbounded), which depends on a
further conjecture that A109812(k)/k is bounded, and the OEIS comment that is not precise.
The statement is vacuous for any i whose 2^i - 1 never appears in the sequence.
-/

namespace OMA.S_oeis_a352920

/-- Lists of the first n+1 terms of A109812 (0-indexed list). Each new term is the smallest
positive integer not yet used that shares no 1-bits with the last term. -/
noncomputable def f : ℕ → List ℕ
  | 0 => [1]
  | n + 1 => f n ++ [sInf {m : ℕ | 0 < m ∧ m ∉ f n ∧ m &&& (f n).getLastD 0 = 0}]

/-- A109812 with offset 1, and b 0 = 0 as convention. -/
noncomputable def b (n : ℕ) : ℕ := if n = 0 then 0 else (f (n - 1)).getD (n - 1) 0

theorem main : ∀ i : ℕ, 4 < i → ∀ n : ℕ, 1 ≤ n → b n = 2 ^ i - 1 →
    i < b (n + 1) / 2 ^ i ∨ i < b (n - 1) / 2 ^ i := by
  sorry

end OMA.S_oeis_a352920
