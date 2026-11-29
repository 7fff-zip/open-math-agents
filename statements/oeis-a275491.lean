import Mathlib

/-!
# OEIS A275491: number of primitive weird numbers below 10^n

Source: https://oeis.org/A275491
Credit: Sudharsan Rajendiran

A275491(n) is the number of primitive weird numbers (A002975) below 10^n. M. F. Hasler (Jul 2016)
notes that it is not known unconditionally whether there are infinitely many primitive weird
numbers, although numerical data provides strong evidence that there are. Following the suggested
answer, we state that A275491(n) tends to infinity (equivalently, there are infinitely many
primitive weird numbers).

Conventions: n is weird iff it is abundant (sigma(n) > 2n) and not semiperfect (no subset of its
proper divisors sums to n); it is primitive weird iff moreover no proper divisor of n is weird.
-/

namespace OMA.S_oeis_a275491

/-- `n` is weird: abundant but not a sum of distinct proper divisors. -/
def Weird (n : ℕ) : Prop :=
  2 * n < ∑ d ∈ n.divisors, d ∧ ¬ ∃ s ⊆ n.properDivisors, ∑ d ∈ s, d = n

/-- `n` is a primitive weird number. -/
def PrimitiveWeird (n : ℕ) : Prop := Weird n ∧ ∀ d ∈ n.properDivisors, ¬ Weird d

/-- A275491(n): the number of primitive weird numbers below 10^n. -/
noncomputable def a (n : ℕ) : ℕ := Set.ncard {m : ℕ | m < 10 ^ n ∧ PrimitiveWeird m}

theorem main : Filter.Tendsto a Filter.atTop Filter.atTop := by
  sorry

end OMA.S_oeis_a275491
