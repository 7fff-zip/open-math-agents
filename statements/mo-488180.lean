import Mathlib

/-!
# Eigenvalue approximation from commuting rank-one operators

Source: https://mathoverflow.net/questions/488180
Credit: @marcusbuffett

A sufficient condition uses uniformly bounded rank-one maps commuting with the individual operators, with the images of the test vector bounded away from zero. The maps can vary with n. The residual supplies an explicit eigenvalue error bound without convergence of the operators.
-/

namespace OMA.S_mo_488180

theorem main :
    ∀ (𝕜 X : Type) [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
      (A : ℕ → X →L[𝕜] X) (x : X) (z : 𝕜),
      (∀ n, IsCompactOperator (A n)) → (∃ M : ℝ, ∀ n, ‖A n‖ ≤ M) →
      Filter.Tendsto (fun n => ‖A n x - z • x‖) Filter.atTop (nhds 0) →
      ∀ (P : ℕ → X →L[𝕜] X) (K δ : ℝ), 0 < δ →
      (∀ n, Module.finrank 𝕜 (LinearMap.range (P n).toLinearMap) = 1) →
      (∀ n y, A n (P n y) = P n (A n y)) →
      (∀ n, ‖P n‖ ≤ K ∧ δ ≤ ‖P n x‖) →
      ∃ η : ℕ → 𝕜, (∀ n, Module.End.HasEigenvalue (A n).toLinearMap (η n)) ∧
        (∀ n, ‖η n - z‖ ≤ (K / δ) * ‖A n x - z • x‖) ∧
        Filter.Tendsto η Filter.atTop (nhds z) := by sorry

end OMA.S_mo_488180
