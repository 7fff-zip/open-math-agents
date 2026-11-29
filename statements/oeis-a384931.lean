import Mathlib

/-!
# A384931: Number of 2-dense sublists of divisors of the number of partitions of n.

Source: https://oeis.org/A384931
Credit: @sobrien032

Omar E. Pol's sequence has offset `0,4`: its first index is 0 and its first
term greater than 1 is the fourth term. For each natural number `n`, let
`p(n) = A000041(n)` be the number of unordered partitions of `n` into
positive parts, counted by Mathlib's finite type `Nat.Partition n`.
A000041 has offset `0,3`; the empty partition gives `p(0) = 1`.

For a positive integer `k`, list its positive divisors in increasing order.
A 2-dense sublist is a maximal nonempty contiguous block in this list in
which each successive divisor `y` satisfies `y ≤ 2 * x` for its predecessor
`x`. As in the entry's Mathematica program, split the list at each failed
comparison. A384931(n) counts the resulting blocks for `k = p(n)`.
Singletons are blocks, so the divisor list of 1 gives one block.

A237271 has offset `1,3` and counts the parts in the symmetric representation
of the sum of the positive divisors of `k`. We use the arithmetic formula
in Amiram Eldar's Mathematica program in https://oeis.org/A237271:
one plus the number of consecutive divisor pairs `(x, y)` for which `y` is
odd and `2 * x ≤ y`. Its argument is the positive integer `k` itself.
Every partition count is positive, so the composition uses only this domain.

The conjecture: "a(n) = A237271(A000041(n)). Conjectured."
-/

namespace OMA.S_oeis_a384931

/-- A000041, including the empty partition at index zero. -/
noncomputable def a000041 (n : ℕ) : ℕ := Fintype.card (Nat.Partition n)

/-- The positive divisors of a positive integer, in increasing order. -/
def sortedDivisors (k : ℕ) : List ℕ := k.divisors.sort (· ≤ ·)

/-- The maximal contiguous 2-dense blocks of the positive divisor list. -/
def denseBlocks (k : ℕ) : List (List ℕ) :=
  (sortedDivisors k).splitBy fun x y => decide (y ≤ 2 * x)

/-- A384931, the number of 2-dense blocks of the divisor list of A000041(n). -/
noncomputable def a (n : ℕ) : ℕ := (denseBlocks (a000041 n)).length

/-- The arithmetic characterization of A237271 at its positive index. -/
def a237271 (k : ℕ) : ℕ :=
  1 + (sortedDivisors k).consecutivePairs.countP
    fun p => decide (Odd p.2 ∧ 2 * p.1 ≤ p.2)

/-- The equality in A384931 holds at every index, starting with zero. -/
theorem main : ∀ n : ℕ, a n = a237271 (a000041 n) := by
  sorry

end OMA.S_oeis_a384931
