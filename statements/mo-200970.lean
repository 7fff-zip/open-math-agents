import Mathlib

/-!
# Probability comparisons in a discrete location family

Take independent draws from a common finite noise distribution and add an arbitrary location parameter to each draw. Locations order the family by the probability-of-superiority criterion. Distinct locations give a total order, and ties give a total preorder. The noise law may be asymmetric and its atom weights need not be equal.

Source: https://mathoverflow.net/questions/200970
Credit: @marcusbuffett
-/

namespace OMA.S_mo_200970

noncomputable def win {ι : Type*} [Fintype ι] (w z : ι → ℝ) (a b : ℝ) : ℝ :=
  ∑ i, ∑ j, if a + z i ≤ b + z j then w i * w j else 0

theorem main : ∀ {ι : Type*} [Fintype ι] [Nonempty ι] (w z : ι → ℝ),
    (∀ i, 0 < w i) → (∑ i, w i) = 1 →
    ∀ a b : ℝ, 1/2 ≤ win w z a b ↔ a ≤ b := by sorry

end OMA.S_mo_200970
