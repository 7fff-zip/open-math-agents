import Mathlib.NumberTheory.Divisors

/-!
# A350120: Every positive even divisor count occurs among centered hexagonal numbers

Source: https://oeis.org/A350120 (Michel Marcus, conjecture by Klaus Purath)
Credit: @Alienchisel

A350090(k) equals the number of positive divisors of 3*k*(k+1)+1
minus one. The conjecture that every positive odd number occurs in
A350090 is stated using this divisor-count formula.
-/

namespace OMA.S_oeis_a350120

/-- The number of positive divisors of the centered hexagonal number at k. -/
def divisorCount (k : ℕ) : ℕ :=
  (3 * k * (k + 1) + 1).divisors.card

theorem main : ∀ n : ℕ, 0 < n → ∃ k : ℕ, 0 < k ∧ divisorCount k = 2 * n := by
  sorry

end OMA.S_oeis_a350120
