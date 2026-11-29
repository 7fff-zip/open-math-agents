import Mathlib

/-!
# Vanishing row sums from reflection of a weighted triangle

Reflect the up-step weights into the horizontal-step weights, with opposite signs at the first level and equal signs afterwards. Every positive row is then antisymmetric. The triangle uses zero initial entries away from column zero.

Source: https://mathoverflow.net/questions/48796
Credit: @marcusbuffett
-/

namespace OMA.S_mo_48796

theorem main : ∀ a f g : ℕ → ℤ → ℝ,
    (∀ k, a 0 k = if k = 0 then 1 else 0) →
    (∀ n k, a (n+1) k = f (n+1) k * a n k + g (n+1) k * a n (k-1)) →
    (∀ k, g 1 k = -f 1 (1-k)) →
    (∀ n k, g (n+2) k = f (n+2) ((n:ℤ)+2-k)) →
    ∀ n : ℕ, ∑ j : Fin (n+2), a (n+1) (j.val : ℤ) = 0 := by sorry

end OMA.S_mo_48796
