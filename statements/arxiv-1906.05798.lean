import Mathlib

/-!
# arXiv 1906.05798: no odd strong alpha number of order (1,1)

Source: https://arxiv.org/abs/1906.05798
Credit: Sudharsan Rajendiran

A Study of @-numbers. A positive integer `n` is a strong alpha number of order `(1,1)` if
`σ(n) = α n` with `α = α₁/α₂`, where `α₁, α₂` are positive integers with
`1 ≤ max(α₁, α₂) ≤ ω(n)` (`σ` the sum of divisors, `ω(n)` the number of distinct prime factors).
The paper conjectures that there is no odd strong alpha number of order `(1,1)` (which would imply
that there are no odd perfect numbers).

Conventions: `σ(n) = α₁/α₂ · n` is written without division as `α₂ σ(n) = α₁ n`; the fraction
`α₁/α₂` need not be in lowest terms (this makes no difference, since reducing only lowers the
maximum). `σ` is `ArithmeticFunction.sigma 1` and `ω` is `ArithmeticFunction.cardDistinctFactors`.
-/

namespace OMA.S_arxiv_1906_05798

open ArithmeticFunction

/-- `n` is a strong alpha number of order `(1,1)`: `σ(n) = (α₁/α₂) n` for some positive integers
`α₁, α₂` with `max(α₁, α₂) ≤ ω(n)`. -/
def IsStrongAlpha (n : ℕ) : Prop :=
  0 < n ∧ ∃ a₁ a₂ : ℕ, 0 < a₁ ∧ 0 < a₂ ∧ max a₁ a₂ ≤ cardDistinctFactors n ∧
    a₂ * sigma 1 n = a₁ * n

theorem main : ∀ n : ℕ, Odd n → ¬ IsStrongAlpha n := by
  sorry

end OMA.S_arxiv_1906_05798
