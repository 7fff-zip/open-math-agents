import Mathlib

/-!
# Catalan numbers as counts of matchings in linearly sized graphs

Source: https://mathoverflow.net/questions/443258/catalan-numbers-from-matchings.
The count includes the empty matching and does not require the matching
to cover every vertex. Isolated vertices do not change the count, so a
linear upper bound suffices for a family with linearly many vertices.
-/

namespace OMA.S_mo_443258

theorem main :
    ∃ C : ℕ, 0 < C ∧ ∀ n : ℕ, 0 < n →
      ∃ (m : ℕ) (G : SimpleGraph (Fin m)),
        m ≤ C * n ∧ {M : G.Subgraph | M.IsMatching}.ncard = catalan n := by
  sorry

end OMA.S_mo_443258
