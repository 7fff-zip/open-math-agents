import Mathlib

/-!
# A273595: prime runs for quadratics with an odd prime linear coefficient.

Source: https://oeis.org/A273595
Credit: @Aryan-Poonacha

The sequence starts at prime index 2, namely the coefficient 3. A run of
length L starts at x = 0, with the positive constant q varying with L.
The prime k-tuple conjecture is used in its usual admissible-translates form.
-/

namespace OMA.S_oeis_a273595

def primeTupleConjecture : Prop := ∀ H : Finset ℕ,
    (∀ m : ℕ, m.Prime → ∃ t : ℕ, ∀ h ∈ H, ¬ m ∣ t+h) →
    ∀ B : ℕ, ∃ q : ℕ, B < q ∧ ∀ h ∈ H, (q+h).Prime

theorem main : primeTupleConjecture → ∀ p : ℕ, p.Prime → 2 < p →
    ∀ L : ℕ, ∃ q : ℕ, 0 < q ∧ ∀ x < L, (q + p*x + x^2).Prime := by
  sorry

end OMA.S_oeis_a273595
