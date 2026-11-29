import Mathlib

/-!
# MathOverflow 425639: only real points on an intersection of certain quadrics

Source: https://mathoverflow.net/questions/425639
Credit: Sudharsan Rajendiran

Let `G` be a finite group and let `X_g` (`g ∈ G`) be complex variables. Consider the system
`X_e = 0`, `X_g = X_{g⁻¹}` for all `g`, `X_g = X_{g'}` whenever `g, g'` are conjugate, and
`∑_{h ∈ G} X_h X_{h⁻¹ g} = X_g - X_g^2` for all `g ≠ e`. The asker observes (verified for all
groups of order at most 15, all non-abelian groups of order at most 23, `Alt_5` and `Sym_5`)
that every complex solution is real, and expects this to hold in general. We state that.

Conventions: `G` is a finite group in `Type`; a solution is `X : G → ℂ`; real means every
`X g` has zero imaginary part.
-/

namespace OMA.S_mo_425639

/-- `X` is a complex solution of the system of the question. -/
def IsSolution {G : Type} [Group G] [Fintype G] (X : G → ℂ) : Prop :=
  X 1 = 0 ∧ (∀ g, X g = X g⁻¹) ∧ (∀ g g', IsConj g g' → X g = X g') ∧
    ∀ g, g ≠ 1 → ∑ h, X h * X (h⁻¹ * g) = X g - X g ^ 2

theorem main :
    ∀ (G : Type) [Group G] [Fintype G] (X : G → ℂ), IsSolution X → ∀ g, (X g).im = 0 := by
  sorry

end OMA.S_mo_425639
