import Mathlib

open scoped Matrix

/-!
# Location of the largest inverse entry of a symmetric M-matrix

Source: https://mathoverflow.net/questions/122662
Credit: @marcusbuffett

A real nonsingular symmetric M-matrix is represented by positive definiteness
and nonpositive off-diagonal entries. Every largest entry of its inverse lies
on the diagonal. Within any fixed entrywise sign pattern, each diagonal position
is possible as the unique maximum, so even the full sign pattern cannot select
a particular index.
-/

namespace OMA.S_mo_122662

theorem main : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ), A.PosDef →
    (∀ i j, i ≠ j → A i j ≤ 0) →
    (∀ i j, i ≠ j → A⁻¹ i j < max (A⁻¹ i i) (A⁻¹ j j)) ∧
    (∀ k, ∃ A' : Matrix (Fin n) (Fin n) ℝ,
      A'.PosDef ∧
      (∀ i j, 0 < A' i j ↔ 0 < A i j) ∧
      (∀ i j, A' i j < 0 ↔ A i j < 0) ∧
      (∀ i j, (i, j) ≠ (k, k) → A'⁻¹ i j < A'⁻¹ k k)) := by
  sorry

end OMA.S_mo_122662
