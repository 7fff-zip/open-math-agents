import Mathlib

/-!
# Embedding a finite poset in a Boolean lattice

The least ground-set size equals the minimum number of rectangles covering the complement of the order relation and contained in that complement. A rectangle has disjoint sides. Testing k therefore needs at most 3^(k·|P|) assignments of left, right or neither. It suffices to test k up to |P|.

Source: https://mathoverflow.net/questions/58014
Credit: @marcusbuffett
-/

namespace OMA.S_mo_58014

theorem main : ∀ (P : Type*) [PartialOrder P] [Fintype P],
    Nonempty (P ↪o Set (Fin (Fintype.card P))) ∧ ∀ k : ℕ,
    (Nonempty (P ↪o Set (Fin k)) ↔
      ∃ color : Fin k → P → Fin 3, ∀ x y : P,
        ¬ x ≤ y ↔ ∃ i, color i x = 1 ∧ color i y = 2) := by sorry

end OMA.S_mo_58014
