import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Set.Finite.Basic

/-!
# Primes ending in three whose square plus one is a sum of two prime squares

A167276 lists primes `p` for which `p² + 1 = x² + y²` with prime `x` and `y`.
Altug Alkan conjectured that infinitely many of its members end in the decimal
digit three (the primes in A030431). This also implies infinitude of A167276.
See https://oeis.org/A167276 and https://oeis.org/A030431.
-/

namespace OMA.S_oeis_a167276

def IsMember (p : ℕ) : Prop :=
  p.Prime ∧ ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ p ^ 2 + 1 = x ^ 2 + y ^ 2

theorem main : Set.Infinite {p : ℕ | IsMember p ∧ p % 10 = 3} := by
  sorry

end OMA.S_oeis_a167276
