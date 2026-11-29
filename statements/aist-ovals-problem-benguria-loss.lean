import Mathlib

/-!
# The Benguria-Loss conjecture for closed curves of length 2π

Source: https://arxiv.org/abs/2609.10775
Credit: @LordMike

For a closed curve γ in ℝ^m (m ≥ 2) of length 2π and class W^{2,2}, parametrized by arc length s, with
curvature κ(s), let λ(γ) be the lowest eigenvalue of the periodic Schrödinger operator −d²/ds² + κ(s)² on
L²(ℝ/2πℤ). Benguria and Loss (2004) conjectured λ(γ) ≥ 1.

Reading used here: λ(γ) ≥ 1 is stated in its variational form (the Rayleigh quotient of
−d²/ds² + κ² is at least 1 on every periodic test function φ), with κ² = ‖γ''‖². γ and φ are taken
smooth (C^∞) and 2π-periodic, with ‖γ'‖ = 1 everywhere. This is equivalent to the W^{2,2} statement:
the form is continuous in H¹ for φ (κ ∈ L²) and in W^{2,2} for γ, and smooth closed unit-speed curves are
dense in the W^{2,2} ones (mollify the unit tangent, renormalize, correct the closing condition ∫γ' = 0).
Multiply covered curves (smaller minimal period) are allowed, as for a map from ℝ/2πℤ.
-/

namespace OMA.S_aist_ovals_problem_benguria_loss

theorem main : ∀ m : ℕ, 2 ≤ m → ∀ γ : ℝ → EuclideanSpace ℝ (Fin m), ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) γ →
    Function.Periodic γ (2 * Real.pi) → (∀ s, ‖deriv γ s‖ = 1) →
    ∀ φ : ℝ → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ → Function.Periodic φ (2 * Real.pi) →
    ∫ s in (0 : ℝ)..2 * Real.pi, (φ s) ^ 2 ≤
      ∫ s in (0 : ℝ)..2 * Real.pi, ((deriv φ s) ^ 2 + ‖deriv (deriv γ) s‖ ^ 2 * (φ s) ^ 2) := by
  sorry

end OMA.S_aist_ovals_problem_benguria_loss
