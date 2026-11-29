import Mathlib

/-!
# OEIS A276116: Least k with bigomega(k n) = bigomega(k n + 1)

Source: https://oeis.org/A276116
Credit: Sudharsan Rajendiran

A276116(n), offset 1, is the least `k` such that `Ω(k n) = Ω(k n + 1)` (`Ω` = A001222, the number of
prime factors with multiplicity), or `-1` if no such `k` exists. The entry asks whether some `n`
has `a(n) = -1`, and Robert Israel (Sep 25 2024) shows that Dickson's conjecture implies that a
suitable `k` always exists. We state this implication: under Dickson's conjecture, for every
`n ≥ 1` there is `k ≥ 1` with `Ω(k n) = Ω(k n + 1)` (so `a(n) ≠ -1` for all `n`).

Conventions: `k` ranges over positive integers (as in the entry's programs, which start at `k = 1`).
Dickson's conjecture: for any finitely many linear forms `a_i x + b_i` with `a_i > 0` such that no
prime divides the product of their values for every `x`, there are infinitely many `x` at which all
of them are prime.
-/

namespace OMA.S_oeis_a276116

/-- Dickson's conjecture. -/
def Dickson : Prop :=
  ∀ (k : ℕ) (a b : Fin k → ℕ), (∀ i, 0 < a i) →
    (∀ p : ℕ, p.Prime → ∃ x : ℕ, ¬ p ∣ ∏ i, (a i * x + b i)) →
    Set.Infinite {x : ℕ | ∀ i, (a i * x + b i).Prime}

theorem main : Dickson → ∀ n : ℕ, 1 ≤ n →
    ∃ k : ℕ, 1 ≤ k ∧ ArithmeticFunction.cardFactors (k * n) =
      ArithmeticFunction.cardFactors (k * n + 1) := by
  sorry

end OMA.S_oeis_a276116
