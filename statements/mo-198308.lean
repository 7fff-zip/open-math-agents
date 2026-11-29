import Mathlib

/-!
# Doubling the diagonal and deleting a subdiagonal can change the solution by a fixed amount

There are examples in every dimension at least two with the diagonal and subdiagonal identically one. The right-hand side stays bounded, and at least one coordinate of the two solutions differs by one half.

Source: https://mathoverflow.net/questions/198308
Credit: @marcusbuffett
-/

namespace OMA.S_mo_198308

open Matrix

def replacement {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if i = j then 2 * A i i else if i.val = j.val+1 then 0 else A i j

theorem main : ∀ n : ℕ, ∃ A : Matrix (Fin (n+2)) (Fin (n+2)) ℝ,
    (∀ i j, i < j → A i j = 0) ∧ (∀ i, A i i = 1) ∧
    (∀ i j, i.val = j.val+1 → A i j = 1) ∧
    (∀ i j, j.val+1 < i.val → A i j < 0) ∧
    ∃ b x y : Fin (n+2) → ℝ, (∀ i, |b i| ≤ 1) ∧ A *ᵥ x = b ∧
      replacement A *ᵥ y = b ∧ ∃ i, |x i - y i| ≥ 1/2 := by sorry

end OMA.S_mo_198308
