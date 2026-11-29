import Mathlib

/-!
# A229086: Numbers k such that the concatenation of the divisors of k written in base 2 is a palindromic number.

Source: https://oeis.org/A229086
Credit: @sobrien032

"Conjecture: a(n) for n > 1 is not equal to A161387, sequence also contains composites."

A229086 lists the positive integers k in increasing order for which the binary word
formed by concatenating their positive divisors in increasing order is a palindrome.
Each divisor is written in base 2 with the most significant digit first and no
leading zeros. A palindrome is a word equal to its reversal. This is the divisor
concatenation referenced as A182621. The offset is 1 (%O 1,2), with a(1) = 1,
so the terms with n > 1 are exactly the qualifying integers k > 1.

A161387 (https://oeis.org/A161387, offset 1, %O 1,1, first term 3) lists the
primes p for which (p - 1)/2 is an odd binary palindrome, in increasing order.
We require p > 2 because the prime 2 gives a nonintegral quotient. For primes
above 2, natural-number division computes the exact integer quotient.

The comparison is between the A229086 tail and the whole of A161387, each
starting at its first retained term. They are strictly increasing, so equality
of the sequences is equivalent to equality of their sets of terms. A composite
is a natural number greater than 1 that is not prime. The entry's preceding
question about composite members is the same existence claim.
-/

namespace OMA.S_oeis_a229086

/-- The binary digits of k in most-significant-first order for positive k. -/
def binaryWord (k : ℕ) : List ℕ :=
  (Nat.digits 2 k).reverse

/-- The binary words of the positive divisors of k, concatenated in increasing divisor order. -/
def divisorWord (k : ℕ) : List ℕ :=
  k.divisors.sort.flatMap binaryWord

/-- The set of terms of A229086, with offset 1. -/
def a229086 : Set ℕ :=
  {k | 0 < k ∧ divisorWord k = (divisorWord k).reverse}

/-- The terms a(n) of A229086 for n > 1. -/
def a229086Tail : Set ℕ :=
  {k | 1 < k ∧ k ∈ a229086}

/-- The set of terms of A161387, with offset 1. -/
def a161387 : Set ℕ :=
  {p | p.Prime ∧ 2 < p ∧ Odd ((p - 1) / 2) ∧
    binaryWord ((p - 1) / 2) = (binaryWord ((p - 1) / 2)).reverse}

/-- The A229086 tail differs from A161387, and A229086 contains a composite. -/
theorem main : a229086Tail ≠ a161387 ∧ ∃ k ∈ a229086, 1 < k ∧ ¬ k.Prime := by
  sorry

end OMA.S_oeis_a229086
