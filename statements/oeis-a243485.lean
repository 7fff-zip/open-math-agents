import Mathlib

/-!
# A243485: Sum of all the products formed by multiplying the corresponding smaller and larger parts of the Goldbach partitions of n.

Source: https://oeis.org/A243485
Credit: @sobrien032

Definition (Wesley Ivan Hurt, 2014; OEIS offset `1,4`). The index `n` is the integer being
partitioned, starting at 1. The second offset component records that the fourth listed term
is the first with absolute value greater than 1. The Lean function is total on naturals,
with an empty sum at 0, outside the listed range.

For each `i` from 1 through `⌊n/2⌋`, the second formula in the entry adds `i * (n - i)`
if both `i` and `n - i` are prime, and 0 otherwise. This counts each unordered prime pair
once by its smaller member and includes equal parts once. The formula also defines the odd
indices, such as `a(5) = 2 * 3`. Natural division by 2 gives the floor, and the summation
bound ensures `i ≤ n`, so natural subtraction gives the ordinary difference. An empty
sum is 0.

Goldbach's conjecture here is the binary conjecture that every even integer greater than 2
is the sum of two primes. Equal primes are allowed, including `4 = 2 + 2`.

The conjecture: "If Goldbach's conjecture is true, a(n) > 0 for all even n > 2."
The entry also separately states that `a(n)` is even for odd `n`.
-/

namespace OMA.S_oeis_a243485

/-- A243485(n), the sum of the products of the unordered prime pairs summing to `n`. -/
def a (n : ℕ) : ℕ :=
  ∑ i ∈ Finset.Icc 1 (n / 2), if i.Prime ∧ (n - i).Prime then i * (n - i) else 0

/-- Every even natural number greater than 2 is the sum of two primes. -/
def Goldbach : Prop :=
  ∀ n : ℕ, 2 < n → Even n → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + q

/-- Under Goldbach's conjecture, the sum is positive at every even index greater than 2. -/
theorem main : Goldbach → ∀ n : ℕ, 2 < n → Even n → 0 < a n := by
  sorry

end OMA.S_oeis_a243485
