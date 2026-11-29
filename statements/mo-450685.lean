import Mathlib

/-!
# Generalized Diophantine m-tuple problem (3 + 3 version)

Source: https://mathoverflow.net/questions/450685

Credit: @max-otc

The question asks whether there exist six pairwise distinct positive integers
a₁,a₂,a₃,b₁,b₂,b₃ such that a_i * b_j + 1 is a perfect square for all i, j in {1,2,3}.
The asker conjectures that no such integers exist, so the statement is the non-existence.
Conventions: indices are Fin 3, and 'distinct' means all six numbers are pairwise different.
No condition is imposed on a_i * a_j + 1 or b_i * b_j + 1.
-/

namespace OMA.S_mo_450685

/-- There are no six pairwise distinct positive integers a₀,a₁,a₂,b₀,b₁,b₂
with a_i * b_j + 1 a perfect square for all i, j. -/
theorem main : ¬ ∃ a b : Fin 3 → ℕ,
    Function.Injective a ∧ Function.Injective b ∧ (∀ i j, a i ≠ b j) ∧
    (∀ i, 0 < a i) ∧ (∀ j, 0 < b j) ∧
    ∀ i j, IsSquare (a i * b j + 1) := by
  sorry

end OMA.S_mo_450685
