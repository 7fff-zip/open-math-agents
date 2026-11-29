import Mathlib

/-!
# A219452: First position of a plateau of length n in the product-of-exponents function A005361.

Source: https://oeis.org/A219452
Credit: @sobrien032

"a(8) is conjectured to be 1770019255373287038727484868192109228823."

A005361 has offset 1,4 and starts at argument 1. It multiplies the positive exponents in
the prime factorization of its argument. At 1 the empty product is 1. The Lean definition
is total on natural numbers, and the plateau definition only uses arguments at least 2.

A219452 has offset 2,1, so its length index starts at 2. The second offset components give
the positions of the first entries greater than 1 in the respective lists. Following the
first OEIS comment and the cited de Koninck–Luca definition, a(n) is the least positive k
for which the n values at k+1 through k+n are equal. Any common value qualifies. The position
is k, and the first argument of A005361 in that block is k+1. The listed a(2) = 2 differs
from the positive-k rule at length 2, where A005361(2) = A005361(3) = 1. We use the explicit
rule for the length-8 conjecture.
-/

namespace OMA.S_oeis_a219452

/-- A005361, obtained by multiplying the exponents in the support of the prime factorization. -/
def expProduct (m : ℕ) : ℕ :=
  m.factorization.prod fun _ e => e

/-- The positive positions immediately before a constant block of n A005361 values. -/
def plateauPositions (n : ℕ) : Set ℕ :=
  {k | 0 < k ∧ ∀ i : Fin n, expProduct (k + 1 + i.val) = expProduct (k + 1)}

/-- The conjectured number is the first position qualifying for a block of length eight. -/
theorem main : IsLeast (plateauPositions 8) 1770019255373287038727484868192109228823 := by
  sorry

end OMA.S_oeis_a219452
