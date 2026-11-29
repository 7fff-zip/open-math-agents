import Mathlib

/-!
# Locally compact vector space over a finite field

Source: https://mathoverflow.net/questions/264812

Wikipedia states: if `K` is a locally compact topological field, then a topological vector
space over `K` is locally compact if and only if it is finite-dimensional. The question
observes that a finite field `𝔽_p` with the discrete topology is a locally compact topological
field and asks what is missing, suggesting that `K` must also be non-discrete.

The comments settle this: the statement is false for finite discrete fields (for example
`𝔽_2^ω` with the product topology is a compact, infinite-dimensional topological vector space
over `𝔽_2`), and with a non-discrete field the statement holds (Riesz's theorem).

Formalized here, with `𝔽_2 = ZMod 2` carrying its discrete topology:

* over every nontrivially normed complete field `𝕜` (such as `ℝ`, `ℂ` or `ℚ_p`), every Hausdorff
  locally compact topological vector space is finite-dimensional;
* over `ZMod 2` there is a Hausdorff locally compact topological vector space that is not
  finite-dimensional.

The second question in the edit, about local fields containing `ℚ_p` carrying a topology other
than the product topology, is not formalized here.
-/

namespace OMA.S_mo_264812

theorem main :
    (∀ (𝕜 : Type) [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] (E : Type) [AddCommGroup E]
      [Module 𝕜 E] [TopologicalSpace E], T2Space E → IsTopologicalAddGroup E →
      ContinuousSMul 𝕜 E → LocallyCompactSpace E → FiniteDimensional 𝕜 E) ∧
    (∃ (E : Type) (_ : AddCommGroup E) (_ : Module (ZMod 2) E) (_ : TopologicalSpace E),
      T2Space E ∧ IsTopologicalAddGroup E ∧ ContinuousSMul (ZMod 2) E ∧
        LocallyCompactSpace E ∧ ¬ FiniteDimensional (ZMod 2) E) := by
  sorry

end OMA.S_mo_264812
