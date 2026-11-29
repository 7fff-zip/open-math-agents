import Mathlib

/-!
# Symmetric bracket-Hadamard matrices of all orders

Source: https://arxiv.org/abs/2307.09736, Conjecture 1.
The bracket parameter bounds the absolute inner product of each pair
of distinct rows. The symmetric version also implies the general one.
-/

namespace OMA.S_arxiv_2307_09736

theorem main :
    ∀ alpha n : ℕ, 3 ≤ alpha → 0 < n → ∃ H : Matrix (Fin n) (Fin n) ℤ,
      H.IsSymm ∧ (∀ i j, H i j = 1 ∨ H i j = -1) ∧
        ∀ i j, i ≠ j → |∑ k, H i k * H j k| ≤ (alpha : ℤ) := by
  sorry

end OMA.S_arxiv_2307_09736
