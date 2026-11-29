import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Set.Finite.Basic

/-!
# A216276: Pseudoprimes and Carmichael numbers in a family with varying exponent

Source: https://oeis.org/A216276 (Marius Coman)
Credit: @Alienchisel

Fix a natural number a and vary the exponent n > 1 in the expression
(a^n + n*a)/(n+1). The two conjectures concern infinitely many base-2
Fermat pseudoprimes when a is a base-2 Fermat pseudoprime, and infinitely
many Carmichael numbers when a is a Carmichael number.
-/

namespace OMA.S_oeis_a216276

/-- A composite positive integer satisfying the base-2 Fermat congruence. -/
def IsBaseTwoFermatPseudoprime (p : ℕ) : Prop :=
  1 < p ∧ ¬ p.Prime ∧ Nat.ModEq p (2 ^ (p - 1)) 1

/-- A composite positive integer satisfying Fermat's congruence for every coprime base. -/
def IsCarmichael (p : ℕ) : Prop :=
  1 < p ∧ ¬ p.Prime ∧ ∀ b : ℕ, Nat.Coprime b p → Nat.ModEq p (b ^ (p - 1)) 1

/-- An integer value of the given quotient for some exponent greater than one. -/
def InFamily (a p : ℕ) : Prop :=
  ∃ n : ℕ, 1 < n ∧ (n + 1) * p = a ^ n + n * a

theorem main :
    (∀ a : ℕ, IsBaseTwoFermatPseudoprime a →
      Set.Infinite {p : ℕ | IsBaseTwoFermatPseudoprime p ∧ InFamily a p}) ∧
    (∀ a : ℕ, IsCarmichael a →
      Set.Infinite {p : ℕ | IsCarmichael p ∧ InFamily a p}) := by
  sorry

end OMA.S_oeis_a216276
