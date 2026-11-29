import Mathlib

/-!
# A226237: Sum of the parts in the Goldbach partitions of 2n.

Source: https://oeis.org/A226237
Credit: @sobrien032

"Goldbach's Conjecture states that every positive even integer > 4 is expressible
as the sum of two odd primes in at least one way. This is logically equivalent
to the statement that a(n) > 0 for n > 2."

Wesley Ivan Hurt defined the sequence in 2013. In `%O 1,2`, the starting index is
1 and the second listed term is the first whose absolute value exceeds 1.

At index `n`, `a n` sums `p + q` over the partitions of `2 * n` into two prime
parts. Each unordered partition is represented
once by `p ≤ q`, including equal parts. Each part lies between `0` and `2 * n`,
and an empty sum is zero. The sequence uses all primes, including 2, so its first
terms are `a 1 = 0` and `a 2 = 4` from the partition `2 + 2` at index 2.
The total Lean definition also gives zero at index 0, outside the OEIS offset.

The statement is an equivalence between two universal propositions. The bound
`4 < m` ensures positivity on the Goldbach side, where `m` is the even integer
itself and both prime parts must be odd. On the sequence side `n` is the
half-input and `2 < n` is the stated index range. The entry gives no other
conjecture.
-/

namespace OMA.S_oeis_a226237

/-- The partitions of `2 * n` into two prime parts, with the smaller part first. -/
def partitions (n : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range (2 * n + 1)).product (Finset.range (2 * n + 1))).filter
    (fun pq => pq.1 ≤ pq.2 ∧ pq.1.Prime ∧ pq.2.Prime ∧ pq.1 + pq.2 = 2 * n)

/-- A226237 at index `n`: the sum of both parts over all Goldbach partitions of `2 * n`. -/
def a (n : ℕ) : ℕ := (partitions n).sum fun pq => pq.1 + pq.2

/-- Goldbach's conjecture for even integers above four is equivalent to positivity of A226237
at every index above two. -/
theorem main :
    (∀ m : ℕ, 4 < m → Even m → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ Odd p ∧ Odd q ∧ p + q = m) ↔
      (∀ n : ℕ, 2 < n → 0 < a n) := by
  sorry

end OMA.S_oeis_a226237
