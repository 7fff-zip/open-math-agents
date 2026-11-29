import Mathlib

/-!
# A066886: Sum of the elements in any transversal of a prime(n) X prime(n) array containing the numbers from 1 to prime(n)^2 in standard orde

Source: https://oeis.org/A066886
Credit: @Aryan-Poonacha
-/

namespace OMA.S_oeis_a066886

/-- The entries of the calendar square are numbered from 1 in row-major order. -/
def entry (p : ℕ) (i j : Fin p) : ℕ := p * i.val + j.val + 1

-- An example of Haga's conjecture selects one prime per row and per column
-- (OEIS A066886, linked calendar-square conjecture). The side p ranges over all primes.
theorem main : ∀ p : ℕ, p.Prime → ∀ σ : Equiv.Perm (Fin p),
    (∀ i, (entry p i (σ i)).Prime) →
    ∑ i, entry p i (σ i) = p * (p ^ 2 + 1) / 2 := by
  sorry

end OMA.S_oeis_a066886
