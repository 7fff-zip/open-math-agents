import Mathlib

/-!
# Lipschitz approximation into arbitrary metric targets

A compact ultrametric domain suffices for any metric target. On each ball of a common radius, take the original value at one representative. Distinct balls are separated by at least that radius, so boundedness of the image yields a global Lipschitz constant.

Source: https://mathoverflow.net/questions/297517
Credit: @marcusbuffett
-/

namespace OMA.S_mo_297517

theorem main : ∀ {X Y : Type*} [MetricSpace X] [CompactSpace X] [IsUltrametricDist X]
    [MetricSpace Y] (f : X → Y), Continuous f → ∀ ε : ℝ, 0 < ε →
    ∃ (g : X → Y) (K : NNReal), LipschitzWith K g ∧ ∀ x, dist (g x) (f x) < ε := by sorry

end OMA.S_mo_297517
