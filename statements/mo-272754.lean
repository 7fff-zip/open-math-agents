import Mathlib

/-!
# How can one prove that the algebra of smooth functions is semisimple?

Source: https://mathoverflow.net/questions/272754

For an open set `U ⊆ ℝ^n`, the ring `C^∞(U)` of smooth real functions on `U` is claimed to be
semisimple. In the comments the asker confirms that semisimple is meant in the sense of a
trivial Jacobson radical. That is the statement here: the Jacobson radical of `C^∞(U)` is zero.
-/

open scoped Manifold ContDiff

namespace OMA.S_mo_272754

/-- For every `n` and every open set `U` of `ℝ^n`, the Jacobson radical (the intersection of the
maximal ideals) of the ring of smooth real functions on `U` is the zero ideal. -/
theorem main :
    ∀ (n : ℕ) (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))),
      Ideal.jacobson (⊥ : Ideal C^∞⟮𝓡 n, U; 𝓘(ℝ), ℝ⟯) = ⊥ := by
  sorry

end OMA.S_mo_272754
