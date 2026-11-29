import Mathlib

/-!
# Lebesgue measurability of singular set

Source: https://mathoverflow.net/questions/235083
Credit: @Aryan-Poonacha

I identify Q with the bounded domain Ω, as clarified in the source comments.
The epsilon-delta inequality below expresses the one-sided little-o remainder.
Lebesgue measurability is measurability in the completion of volume.
-/

namespace OMA.S_mo_235083

open MeasureTheory

def superdifferential {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (f : Ω → ℝ) (x : Ω) : Set (EuclideanSpace ℝ (Fin d)) :=
  {p | ∀ ε > 0, ∃ δ > 0, ∀ y : Ω, dist y x < δ →
    f y ≤ f x + inner ℝ p (y.val - x.val) + ε * dist y x}

theorem main : ∀ (d : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin d))),
    IsOpen Ω → IsConnected Ω → Bornology.IsBounded Ω → ∀ f : Ω → ℝ,
    (Continuous f ∨ UpperSemicontinuous f) →
    NullMeasurableSet (Subtype.val '' {x : Ω | superdifferential f x = ∅}) volume := by
  sorry

end OMA.S_mo_235083
