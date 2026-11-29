import Mathlib

/-!
# Point evaluation for polynomials on the circle

Source: https://arxiv.org/abs/2509.22035
Credit: @max-otc

Conjecture: C_{d,p} ≤ d*p/2 + 1 for all real p ≥ 2 and all degrees d, where C_{d,p} is the
smallest C with ‖P‖_∞^p ≤ C ‖P‖_p^p for all complex polynomials P of degree d.
Conventions: the L^p norm is on the unit circle with normalized measure dθ/(2π) (consistent with
C_{d,2} = d+1). Degree d is formalized as natDegree ≤ d (same constant, since degree exactly d is dense).
The sup norm is expressed by requiring the inequality at every point of the circle.
-/

namespace OMA.S_arxiv_2509_22035

open MeasureTheory

/-- The p-th power of the L^p norm of P on the unit circle, normalized measure. -/
noncomputable def lpPow (P : Polynomial ℂ) (p : ℝ) : ℝ :=
  (1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
    ‖P.eval (Complex.exp (θ * Complex.I))‖ ^ p

theorem main : ∀ (d : ℕ) (p : ℝ), 2 ≤ p → ∀ P : Polynomial ℂ, P.natDegree ≤ d →
    ∀ θ : ℝ, ‖P.eval (Complex.exp (θ * Complex.I))‖ ^ p ≤
      ((d : ℝ) * p / 2 + 1) * lpPow P p := by
  sorry

end OMA.S_arxiv_2509_22035
