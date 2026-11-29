import Mathlib

namespace OMA.S_arxiv_2109_11006

def angleInArc (a b : ℝ) (z : ℂ) : Prop :=
  ∃ m : ℤ,
    a ≤ Complex.arg z / (2 * Real.pi) + (m : ℝ) ∧
      Complex.arg z / (2 * Real.pi) + (m : ℝ) ≤ b

noncomputable def arcRootCount (f : Polynomial ℂ) (a b : ℝ) : ℕ := by
  classical
  exact (f.roots.filter (angleInArc a b)).card

noncomputable def angularDiscrepancy (f : Polynomial ℂ) : ℝ :=
  sSup {s : ℝ | ∃ a b : ℝ, a ≤ b ∧ b < a + 1 ∧
    s = (arcRootCount f a b : ℝ) / (f.natDegree : ℝ) - (b - a)}

noncomputable def unitCircleMaximum (f : Polynomial ℂ) : ℝ :=
  sSup {s : ℝ | ∃ z : ℂ, ‖z‖ = 1 ∧ s = ‖f.eval z‖}

noncomputable def height (f : Polynomial ℂ) : ℝ :=
  Real.log (unitCircleMaximum f / Real.sqrt ‖f.coeff 0 * f.leadingCoeff‖) /
    (f.natDegree : ℝ)

/-- The least universal constant in the angular Erdős–Turán inequality. -/
theorem main :
    IsLeast {C : ℝ | ∀ f : Polynomial ℂ, 0 < f.natDegree → f.coeff 0 ≠ 0 →
      angularDiscrepancy f ≤ C * Real.sqrt (height f)} (Real.sqrt 2) := by
  sorry

end OMA.S_arxiv_2109_11006
