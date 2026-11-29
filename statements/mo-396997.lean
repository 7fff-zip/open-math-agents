import Mathlib

/-!
# The missing Moore graph

Source: https://mathoverflow.net/questions/396997
Credit: @petepp2

A `d`-regular graph of diameter `k` on `1 + d ∑_{i<k} (d-1)^i` vertices is a Moore graph. By the
Hoffman–Singleton theorem and Damerell's results, a Moore graph with `d > 2`, `k > 1` is the
Petersen graph, the Hoffman–Singleton graph, or a hypothetical `57`-regular graph of diameter `2` on
`1 + 57 + 57·56 = 3250` vertices. A 2020 arXiv preprint (in Russian) claims that the last one does
not exist; the question asks whether this is correct, i.e. whether the problem is solved.

We state the non-existence of a `57`-regular graph of diameter `2` on `3250` vertices.
-/

namespace OMA.S_mo_396997

/-- MathOverflow 396997: there is no Moore graph of degree `57` and diameter `2`. -/
theorem main : ¬ ∃ G : SimpleGraph (Fin 3250), ∃ _ : DecidableRel G.Adj,
    G.IsRegularOfDegree 57 ∧ G.diam = 2 := by
  sorry

end OMA.S_mo_396997
