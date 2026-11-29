import Mathlib

/-!
# Opposite-nearest neighbor algorithm vs. nearest neighbor algorithm

Source: https://mathoverflow.net/questions/384373
Credit: @Aryan-Poonacha
-/

namespace OMA.S_mo_384373

-- A permutation lists each of the n+1 cities once, starting at position zero.
-- The terminal position contributes zero because there is no return edge.
def outgoing {n : ℕ} (w : Fin (n+1) → Fin (n+1) → ℝ)
    (p : Equiv.Perm (Fin (n+1))) (i : Fin (n+1)) : ℝ :=
  if h : i.val + 1 < n+1 then w (p i) (p ⟨i.val + 1, h⟩) else 0

theorem main : ∃ (n : ℕ) (w : Fin (n+1) → Fin (n+1) → ℝ)
    (p q : Equiv.Perm (Fin (n+1))),
    (∀ a b, w a b = w b a) ∧ (∀ a b, a ≠ b → 0 < w a b) ∧
    (∀ a b c d, a ≠ b → c ≠ d → w a b = w c d →
      (a = c ∧ b = d) ∨ (a = d ∧ b = c)) ∧
    (∀ i j, i < j → outgoing w p i ≤ w (p i) (p j)) ∧
    (∀ i j, i < j → w (q i) (q j) ≤ outgoing w q i) ∧
    (∑ i, outgoing w q i) < ∑ i, outgoing w p i := by
  sorry

end OMA.S_mo_384373
