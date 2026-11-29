import Mathlib

/-!
# A205827: A rewrite of Firoozbakht's conjecture

Source: https://oeis.org/A205827
Credit: @Aryan-Poonacha
-/

namespace OMA.S_oeis_a205827

/-- The k-th prime, with p 1 = 2 as in the source. -/
noncomputable def p (k : ℕ) : ℝ := Nat.nth Nat.Prime (k - 1)

/-- The ratio inequality is equivalent to Firoozbakht's conjecture that
the successive k-th roots of the k-th primes strictly decrease. -/
theorem main :
    (∀ k : ℕ, 1 ≤ k → (p (k + 1) / p k) ^ k < p k) ↔
    (∀ k : ℕ, 1 ≤ k → p (k + 1) ^ (1 / ((k : ℝ) + 1)) < p k ^ (1 / (k : ℝ))) := by
  sorry

end OMA.S_oeis_a205827
