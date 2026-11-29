import Mathlib

/-!
# Primitive pseudoperfect numbers and σ(n) < 2^{d(n)}

Source: https://mathoverflow.net/questions/145144
Credit: @jarrettbranch

A number is pseudoperfect (semiperfect) if it is the sum of some set of distinct proper divisors of
itself, and primitive pseudoperfect if moreover no proper divisor of it is pseudoperfect. The
question: *Determine whether if n is a primitive pseudoperfect (semiperfect) number, then
σ(n) < 2^{σ_0(n)}* (verified for the first 10000 terms).

Conventions:
* `n ≥ 1`; proper divisors are `Nat.properDivisors`; `σ_0(n)` is the number of divisors.
* `main` states the affirmative answer.
-/

namespace OMA.S_mo_145144

/-- `n` is pseudoperfect. -/
def Pseudoperfect (n : ℕ) : Prop := 0 < n ∧ ∃ S ⊆ n.properDivisors, S.sum id = n

/-- `n` is primitive pseudoperfect. -/
def PrimitivePseudoperfect (n : ℕ) : Prop :=
  Pseudoperfect n ∧ ∀ d ∈ n.properDivisors, ¬ Pseudoperfect d

/-- The question of mo-145144, in the affirmative. -/
theorem main : ∀ n : ℕ, PrimitivePseudoperfect n →
    ArithmeticFunction.sigma 1 n < 2 ^ n.divisors.card := by
  sorry

end OMA.S_mo_145144
