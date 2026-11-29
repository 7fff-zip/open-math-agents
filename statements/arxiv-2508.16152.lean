import Mathlib

open MeasureTheory
open scoped ContDiff

namespace OMA.S_arxiv_2508_16152

abbrev Plane := ℝ × ℝ

def unitSquare : Set Plane :=
  Set.Ioo (-(1 : ℝ) / 2) (1 / 2) ×ˢ Set.Ioo (-(1 : ℝ) / 2) (1 / 2)

noncomputable def mass (u : Plane → ℂ) : ℝ :=
  ∫ p : Plane, ‖u p‖ ^ 2 ∂(volume.restrict unitSquare)

noncomputable def magneticX (B : ℝ) (u : Plane → ℂ) (p : Plane) : ℂ :=
  fderiv ℝ u p (1, 0) + Complex.I * ((B * p.2 / 2 : ℝ) : ℂ) * u p

noncomputable def magneticY (B : ℝ) (u : Plane → ℂ) (p : Plane) : ℂ :=
  fderiv ℝ u p (0, 1) - Complex.I * ((B * p.1 / 2 : ℝ) : ℂ) * u p

noncomputable def quadraticForm (a B : ℝ) (u : Plane → ℂ) : ℝ :=
  ∫ p : Plane, a⁻¹ ^ 2 * ‖magneticX B u p‖ ^ 2 +
    a ^ 2 * ‖magneticY B u p‖ ^ 2 ∂(volume.restrict unitSquare)

noncomputable def lowestEigenvalue (a B : ℝ) : ℝ :=
  sInf {r | ∃ u : Plane → ℂ,
    ContDiff ℝ ∞ u ∧ HasCompactSupport u ∧ tsupport u ⊆ unitSquare ∧
      0 < mass u ∧ r = quadraticForm a B u / mass u}

/-- Conjecture 1, the magnetic Dirichlet ground state is minimized by the square. -/
theorem main :
    ∀ a B : ℝ, 0 < a → lowestEigenvalue 1 B ≤ lowestEigenvalue a B := by
  sorry

end OMA.S_arxiv_2508_16152
