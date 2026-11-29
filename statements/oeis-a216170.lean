import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Set.Finite.Basic

/-!
# A216170: Fermat pseudoprimes in a family of polynomial quotients

Source: https://oeis.org/A216170 (Marius Coman)
Credit: @Alienchisel

For every natural exponent m > 1, the conjecture predicts infinitely
many base-2 Fermat pseudoprimes of the form (n^m + m*n)/(m+1).
Writing this as an equality after multiplying by m+1 requires the
quotient to be an integer.
-/

namespace OMA.S_oeis_a216170

/-- A composite positive integer satisfying the base-2 Fermat congruence. -/
def IsBaseTwoFermatPseudoprime (p : ℕ) : Prop :=
  1 < p ∧ ¬ p.Prime ∧ Nat.ModEq p (2 ^ (p - 1)) 1

theorem main : ∀ m : ℕ, 1 < m →
    Set.Infinite {p : ℕ | IsBaseTwoFermatPseudoprime p ∧
      ∃ n : ℕ, 0 < n ∧ (m + 1) * p = n ^ m + m * n} := by
  sorry

end OMA.S_oeis_a216170
