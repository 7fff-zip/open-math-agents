import Mathlib

/-!
MathOverflow 453935. Implicit selections when the Jacobian loses rank.
https://mathoverflow.net/questions/453935
Credit: @marcusbuffett

The four Penrose equations specify the pseudoinverse of A. Even in one
dimension, containment of the parameter derivative's range in that of
the state derivative does not guarantee a local selection.
-/
namespace OMA.S_mo_453935
open Filter Topology

theorem main : ∀ (D X Y : Type) [NormedAddCommGroup D] [InnerProductSpace ℝ D]
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [NormedAddCommGroup Y]
    [InnerProductSpace ℝ Y] [FiniteDimensional ℝ D] [FiniteDimensional ℝ X]
    [FiniteDimensional ℝ Y], Module.finrank ℝ Y ≤ Module.finrank ℝ X →
    ∀ (f : D × X → Y) (p₀ : D) (x₀ : X) (A : X →L[ℝ] Y) (B : D →L[ℝ] Y),
    f (p₀,x₀) = 0 → HasStrictFDerivAt f (B.coprod A) (p₀,x₀) →
    (∀ u, ∃ v, B u = A v) →
    ∃ (s : D → X) (P : Y →L[ℝ] X),
      (∀ x, A (P (A x)) = A x) ∧ (∀ y, P (A (P y)) = P y) ∧
      (∀ y z, inner ℝ (A (P y)) z = inner ℝ y (A (P z))) ∧
      (∀ x z, inner ℝ (P (A x)) z = inner ℝ x (P (A z))) ∧
      s p₀ = x₀ ∧ (∀ᶠ p in 𝓝 p₀, f (p,s p) = 0) ∧ HasStrictFDerivAt s (P.comp B) p₀ := by sorry
end OMA.S_mo_453935
