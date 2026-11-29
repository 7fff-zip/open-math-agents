import Mathlib

/-!
# OEIS A139544: numbers which are not the difference of two squares of positive integers

Source: https://oeis.org/A139544
Credit: Sudharsan Rajendiran

A139544 lists the numbers which are not the difference of two squares of positive integers. The
entry conjectures that these numbers do not occur in A139491, the list of the numbers m arising in
A139490: those m for which, for some n, the quadratic form x^2 + n x y + y^2 represents exactly
the same primes as the quadratic form x^2 + m y^2. We state the conjecture as: whenever n >= 1 and
m >= 1 are such that the two forms represent the same primes, m is a difference u^2 - v^2 of two
squares of positive integers.

Conventions: n and m are positive integers (the entries consider n, m >= 1); a form represents the
prime p if p = Q(x, y) for some integers x, y.
-/

namespace OMA.S_oeis_a139544

/-- m is the difference of two squares of positive integers, i.e. m is not in A139544. -/
def IsDiffSq (m : ℕ) : Prop := ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ (m : ℤ) = u ^ 2 - v ^ 2

/-- x^2 + n x y + y^2 and x^2 + m y^2 represent exactly the same primes. -/
def SamePrimes (n m : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime →
    ((∃ x y : ℤ, (p : ℤ) = x ^ 2 + n * x * y + y ^ 2) ↔ (∃ x y : ℤ, (p : ℤ) = x ^ 2 + m * y ^ 2))

theorem main : ∀ n m : ℕ, 1 ≤ n → 1 ≤ m → SamePrimes n m → IsDiffSq m := by
  sorry

end OMA.S_oeis_a139544
