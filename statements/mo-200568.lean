import Mathlib

/-!
# MathOverflow 200568: commuting interval maps without common fixed points

Source: https://mathoverflow.net/questions/200568
Credit: Sudharsan Rajendiran

Boyce and Huneke (1967) found commuting continuous self-maps of a closed interval with no common
fixed point. Boyce stated without proof that, for such commuting maps `f, g` without a common fixed
point whose composition has finitely many fixed points, the composition `f ∘ g` must have at least
`11` fixed points; the question asks why (it is proved in the literature only for small cases, e.g.
`7` fixed points). We state Boyce's claim.

Conventions: the closed interval is `[0, 1] = Set.Icc 0 1` (any nondegenerate closed interval is
equivalent by an affine change of variable); `f, g : ℝ → ℝ` are continuous on `[0, 1]` and map it
into itself, and commuting, fixed points and common fixed points are all taken inside `[0, 1]`.
-/

namespace OMA.S_mo_200568

/-- The fixed points of `f ∘ g` in `[0, 1]`. -/
def fixComp (f g : ℝ → ℝ) : Set ℝ := {x | x ∈ Set.Icc (0 : ℝ) 1 ∧ f (g x) = x}

theorem main :
    ∀ f g : ℝ → ℝ,
      ContinuousOn f (Set.Icc 0 1) → ContinuousOn g (Set.Icc 0 1) →
      Set.MapsTo f (Set.Icc 0 1) (Set.Icc 0 1) → Set.MapsTo g (Set.Icc 0 1) (Set.Icc 0 1) →
      (∀ x ∈ Set.Icc (0 : ℝ) 1, f (g x) = g (f x)) →
      (∀ x ∈ Set.Icc (0 : ℝ) 1, ¬ (f x = x ∧ g x = x)) →
      (fixComp f g).Finite → 11 ≤ (fixComp f g).ncard := by
  sorry

end OMA.S_mo_200568
