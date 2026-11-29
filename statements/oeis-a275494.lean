import Mathlib

/-!
# OEIS A275494: Primitive weird numbers between 2^n and 2^(n+1)

Source: https://oeis.org/A275494
Credit: Sudharsan Rajendiran

A275494(n) counts primitive weird numbers (A002975) between `2^n` and `2^(n+1)`. The entry notes that
it is not known unconditionally whether there are infinitely many primitive weird numbers, although
numerical data (the rapidly growing counts in this sequence) provide strong evidence that there are.
We state the conjectured answer: there are infinitely many primitive weird numbers (equivalently,
A275494(n) > 0 for infinitely many `n`).

Conventions: Mathlib's `Nat.Weird n` means `n` is abundant (the sum of its proper divisors exceeds
`n`) and not pseudoperfect (`n` is not a sum of distinct proper divisors). A weird number is
primitive if none of its proper divisors is weird.
-/

namespace OMA.S_oeis_a275494

/-- A primitive weird number: a weird number with no proper weird divisor. -/
def PrimitiveWeird (n : ℕ) : Prop :=
  Nat.Weird n ∧ ∀ d ∈ n.properDivisors, ¬ Nat.Weird d

theorem main : Set.Infinite {n : ℕ | PrimitiveWeird n} := by
  sorry

end OMA.S_oeis_a275494
