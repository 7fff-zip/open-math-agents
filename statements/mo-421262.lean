import Mathlib

/-!
# Does periodic pattern arise in syndetic pattern

Source: https://mathoverflow.net/questions/421262

A set `I ⊆ ℕ` is `t`-syndetic if every `n` has some `s ≤ t` with `n + s ∈ I`. The question
asks: if `I, J ⊆ ℕ` are `t`-syndetic and `(J - J) ∩ I = ∅`, must there be `a ∈ ℕ` and sets
`A_I, A_J ⊆ {0, …, a - 1}` such that `J ⊆* aℕ + A_J`, `I ⊆* aℕ + A_I` (inclusion up to a
finite set) and `((A_J - A_J) + aℕ) ∩ (A_I + aℕ) = ∅`? This file states that the answer is no.
-/

namespace OMA.S_mo_421262

theorem main : ¬ ∀ (t : ℕ) (I J : Set ℕ),
    (∀ n, ∃ s ≤ t, n + s ∈ I) → (∀ n, ∃ s ≤ t, n + s ∈ J) →
    (∀ j₁ ∈ J, ∀ j₂ ∈ J, j₂ ≤ j₁ → j₁ - j₂ ∉ I) →
    ∃ (a : ℕ) (AI AJ : Set ℕ), AI ⊆ Set.Iio a ∧ AJ ⊆ Set.Iio a ∧
      (J \ {n | ∃ k, ∃ b ∈ AJ, n = a * k + b}).Finite ∧
      (I \ {n | ∃ k, ∃ b ∈ AI, n = a * k + b}).Finite ∧
      ∀ b₁ ∈ AJ, ∀ b₂ ∈ AJ, b₂ ≤ b₁ → ∀ c ∈ AI, ∀ k l : ℕ, b₁ - b₂ + a * k ≠ c + a * l := by
  sorry

end OMA.S_mo_421262
