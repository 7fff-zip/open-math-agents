import Mathlib

namespace OMA.S_mo_360654

/-- Let `U` be a finite-dimensional subspace of an infinite-dimensional Banach space `X` (over
`ℝ` or `ℂ`) and let `ε > 0`. Is there a finite-codimensional subspace `V` of `X` with
`U ∩ V = {0}` and `‖u‖ ≤ (1 + ε) ‖u + v‖` for every `u ∈ U`, `v ∈ V`? -/
theorem main :
    ∀ (𝕜 : Type) [RCLike 𝕜] (X : Type) [NormedAddCommGroup X] [NormedSpace 𝕜 X]
      [CompleteSpace X], ¬ FiniteDimensional 𝕜 X →
      ∀ (U : Submodule 𝕜 X), FiniteDimensional 𝕜 U → ∀ ε : ℝ, 0 < ε →
        ∃ V : Submodule 𝕜 X, FiniteDimensional 𝕜 (X ⧸ V) ∧ U ⊓ V = ⊥ ∧
          ∀ u ∈ U, ∀ v ∈ V, ‖u‖ ≤ (1 + ε) * ‖u + v‖ := by
  sorry

end OMA.S_mo_360654
