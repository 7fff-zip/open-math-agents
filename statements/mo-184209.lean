import Mathlib

/-!
# Schoenberg's rational polygon problem

Source: https://mathoverflow.net/questions/184209
Credit: @petepp2

A polygon is rational if all its sides and diagonals are rational. Schoenberg asked: can any given
polygon be approximated as closely as we like by a rational polygon? Mordell showed that rational
quadrilaterals are dense; the source asks about the current status (already for pentagons it is not
known whether rational ones are dense).

We state the positive answer for every number `n` of vertices, for arbitrary `n`-tuples of points
of the Euclidean plane: every tuple is approximated by a tuple with all pairwise distances
rational. This is equivalent to the polygon version: the condition does not depend on the order of
the vertices, tuples in general position are dense, and every tuple in general position is a simple
polygon in a suitable order (simplicity being an open condition).
-/

namespace OMA.S_mo_184209

/-- MathOverflow 184209 (Schoenberg): every finite configuration of points in the plane can be
approximated arbitrarily well by one with all pairwise distances rational. -/
theorem main : ∀ n : ℕ, ∀ P : Fin n → EuclideanSpace ℝ (Fin 2), ∀ ε : ℝ, 0 < ε →
    ∃ Q : Fin n → EuclideanSpace ℝ (Fin 2), (∀ i, dist (P i) (Q i) < ε) ∧
      ∀ i j, ∃ q : ℚ, dist (Q i) (Q j) = q := by
  sorry

end OMA.S_mo_184209
