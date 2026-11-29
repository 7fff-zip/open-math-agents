import Mathlib

/-! MathOverflow 499078. A sufficient test for injectivity is a strict
relative Lipschitz bound. One can test it in a family of continuous
seminorms separating the points of the embedded image. -/
namespace OMA.S_mo_499078

theorem main :
    ∀ (𝕜 X Y J : Type*) [NontriviallyNormedField 𝕜]
      [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X]
      [IsTopologicalAddGroup X] [ContinuousSMul 𝕜 X]
      [AddCommGroup Y] [Module 𝕜 Y] [TopologicalSpace Y]
      [IsTopologicalAddGroup Y] [ContinuousSMul 𝕜 Y]
      (f ι : X → Y), Continuous f → Topology.IsEmbedding ι →
      ∀ p : J → Seminorm 𝕜 Y, (∀ j, Continuous (p j)) →
      (∀ x y, x ≠ y → ∃ j, 0 < p j (ι x - ι y)) →
      ∀ k : ℝ, 0 ≤ k → k < 1 →
      (∀ j x y, p j (f x - f y) ≤ k * p j (ι x - ι y)) →
      Function.Injective (fun x => f x + ι x) := by sorry

end OMA.S_mo_499078
