import Mathlib

/-!
# A277190: prime indices and the number of Stern polynomial factors.

Source: https://oeis.org/A277190
Credit: @Aryan-Poonacha

The factor count is over the rationals, as in the linked PARI definitions.
The recursion keeps B(n) and B(n+1) together.
-/

namespace OMA.S_oeis_a277190

open Polynomial

noncomputable def sternPair : ℕ → Polynomial ℚ × Polynomial ℚ
  | 0 => (0,1)
  | n+1 =>
    let ab := sternPair ((n+1)/2)
    if (n+1)%2 = 0 then (X*ab.1, ab.1+ab.2) else (ab.1+ab.2, X*ab.2)
termination_by n => n
decreasing_by omega

noncomputable def factorsAt (n : ℕ) : ℕ :=
  (UniqueFactorizationMonoid.normalizedFactors (sternPair n).1).card

def member (n : ℕ) : Prop := 0 < n ∧ factorsAt n ≠ n.primeFactorsList.length

theorem main : (∀ p : ℕ, p.Prime → Irreducible (sternPair p).1) →
    ∀ n : ℕ, member n → ¬ n.Prime := by
  sorry

end OMA.S_oeis_a277190
