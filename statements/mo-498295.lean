import Mathlib

/-!
# A star graph has two good walks with common endpoints

Source: https://mathoverflow.net/questions/498295

This verifies the proposed counterexample to the good-walk observation.
For k = 3, a good walk has five vertex occurrences and its vertices cannot
all occur in a three-vertex path. The center is 0 and the endpoints are 1
and 2.
-/

namespace OMA.S_mo_498295

theorem main :
    let G := SimpleGraph.starGraph (0 : Fin 5)
    let good := fun (w : G.Walk 1 2) =>
      w.length = 4 ∧
        ¬ ∃ (a b : Fin 5) (p : G.Walk a b),
          p.IsPath ∧ p.length = 2 ∧ w.support.toFinset ⊆ p.support.toFinset
    G.IsAcyclic ∧ ∃ w₁ w₂ : G.Walk 1 2,
      w₁.support = [1, 0, 3, 0, 2] ∧ w₂.support = [1, 0, 4, 0, 2] ∧
      w₁ ≠ w₂ ∧ good w₁ ∧ good w₂ := by
  sorry

end OMA.S_mo_498295
