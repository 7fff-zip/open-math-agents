import Mathlib

/-!
# A066885: a(n) = (prime(n)^2 + 1)/2.

Source: https://oeis.org/A066885
Credit: @Aryan-Poonacha
-/

namespace OMA.S_oeis_a066885

/-- Entry in the standard row-major ordering of the calendar square. -/
def entry (p : ℕ) (i j : Fin p) : ℕ := p * i.val + j.val + 1

-- A066885 begins with the second prime. Haga's examples select one prime
-- per row and per column (calendar-square conjecture linked by A066885).
-- Both equalities of means with (p² + 1)/2 are written with denominators cleared.
theorem main : ∀ p : ℕ, p.Prime → 2 < p →
    (2 * (∑ i ∈ Finset.range (p ^ 2), (i + 1)) = p ^ 2 * (p ^ 2 + 1)) ∧
    (∀ σ : Equiv.Perm (Fin p), (∀ i, (entry p i (σ i)).Prime) →
      2 * (∑ i, entry p i (σ i)) = p * (p ^ 2 + 1)) := by
  sorry

end OMA.S_oeis_a066885
