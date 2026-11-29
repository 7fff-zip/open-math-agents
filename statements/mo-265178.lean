import Mathlib

/-!
# A nonnegative solution supported on a column basis

Source: https://mathoverflow.net/questions/265178
Credit: @marcusbuffett
-/

namespace OMA.S_mo_265178

theorem main :
    ∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ),
      (∀ i j, A i j = 0 ∨ A i j = 1) →
      (∃ x : Fin n → ℝ, (∀ j, 0 ≤ x j) ∧ A.mulVec x = b) →
      ∃ (B : Set (Fin n)) (y : Fin n → ℝ),
        LinearIndepOn ℝ (fun j i => A i j) B ∧
        Submodule.span ℝ ((fun j i => A i j) '' B) =
          Submodule.span ℝ (Set.range (fun j i => A i j)) ∧
        (∀ j, 0 ≤ y j) ∧ (∀ j ∉ B, y j = 0) ∧ A.mulVec y = b := by sorry

end OMA.S_mo_265178
