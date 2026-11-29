import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Set.Finite.Basic

/-!
# A327741: Infinitely many prime triples in the given quadratic families

Source: https://oeis.org/A327741 (J. M. Bergot and Robert Israel)
Credit: @Alienchisel

The entry gives a family of three quadratic expressions in u. The
generalized Bunyakovsky conjecture predicts that, for each admissible
pair s, t, infinitely many positive u make all three expressions prime.

For natural s and t, the source bound (sqrt(2) - 1) * s < t is equivalent
to 2 * s^2 < (s + t)^2. This bound together with t < s ensures that both
differences in the quadratic expressions are positive.
-/

namespace OMA.S_oeis_a327741

/-- All three terms of the prime progression given by s, t, and u are prime. -/
def IsPrimeTriple (s t u : ℕ) : Prop :=
  (u ^ 2 * (s ^ 2 + t ^ 2) ^ 2 + 1).Prime ∧
  (u ^ 2 * (s ^ 2 + 2 * s * t - t ^ 2) ^ 2 + 1).Prime ∧
  (u ^ 2 * (2 * s * t + t ^ 2 - s ^ 2) ^ 2 + 1).Prime

theorem main : ∀ s t : ℕ, t < s → 2 * s ^ 2 < (s + t) ^ 2 →
    Set.Infinite {u : ℕ | 0 < u ∧ IsPrimeTriple s t u} := by
  sorry

end OMA.S_oeis_a327741
