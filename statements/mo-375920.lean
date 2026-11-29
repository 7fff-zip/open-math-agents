import Mathlib

open Finset

namespace OMA.S_mo_375920

/-- A sufficient condition for a tuple of weights `w₀, …, w_{n-1}` (natural numbers) to be
"good", i.e. to split into two parts of equal total weight: the weights are sorted, each
`wᵢ` is at most `1 + w₀ + ⋯ + w_{i-1}`, and the total weight is even. -/
theorem main :
    ∀ (n : ℕ) (w : ℕ → ℕ), (∀ i j, i ≤ j → j < n → w i ≤ w j) →
      (∀ i < n, w i ≤ 1 + ∑ j ∈ range i, w j) → Even (∑ j ∈ range n, w j) →
      ∃ J ⊆ range n, ∑ j ∈ J, w j = ∑ j ∈ range n \ J, w j := by
  sorry

end OMA.S_mo_375920
