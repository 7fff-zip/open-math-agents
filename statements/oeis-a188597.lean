import Mathlib

/-!
# OEIS A188597: Odd deficient numbers with record abundancy

Source: https://oeis.org/A188597
Credit: Sudharsan Rajendiran

A188597 lists the odd deficient numbers `k` (`sigma(k) < 2k`) whose abundancy `sigma(k)/k` is
closer to 2 than that of any smaller odd deficient number. Alexander Violette (Sep 26 2025) notes
that the number of terms not divisible by 7 is conjectured to be infinite provided no odd perfect
numbers exist. We state this implication: if no odd number `k` has `sigma(k) = 2k`, then infinitely
many terms are not divisible by 7.

Conventions: abundancy is compared in `ℚ`; since deficient numbers have abundancy below 2, being
closer to 2 means having strictly larger abundancy.
-/

namespace OMA.S_oeis_a188597

/-- The abundancy `sigma(k)/k` as a rational number. -/
def abund (k : ℕ) : ℚ := (ArithmeticFunction.sigma 1 k : ℚ) / k

/-- `k` is odd and deficient. -/
def OddDef (k : ℕ) : Prop := Odd k ∧ ArithmeticFunction.sigma 1 k < 2 * k

/-- `k` is a term of A188597: odd deficient, with abundancy larger than every smaller odd deficient
number. -/
def IsTerm (k : ℕ) : Prop := OddDef k ∧ ∀ m : ℕ, m < k → OddDef m → abund m < abund k

theorem main :
    (∀ k : ℕ, Odd k → ArithmeticFunction.sigma 1 k ≠ 2 * k) →
      Set.Infinite {k : ℕ | IsTerm k ∧ ¬ 7 ∣ k} := by
  sorry

end OMA.S_oeis_a188597
