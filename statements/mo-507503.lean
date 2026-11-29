import Mathlib

/-!
# Sum of parallelepiped volumes spanned by six vectors in R^3

Source: https://mathoverflow.net/questions/507503

Credit: @max-otc

Claim: for six vectors x_1..x_6 in R^3 with sum of squared norms equal to 3, the sum over i<j<k of |det(x_i,x_j,x_k)| is at most sqrt(10+4*sqrt 5).
Vectors are modelled as functions Fin 3 → ℝ, and the squared norm is the sum of squared coordinates.
Not stated here: the equality case (the icosahedron configuration) and the heuristic remarks.
-/

namespace OMA.S_mo_507503

/-- Sum of |det(x_i,x_j,x_k)| over all triples i<j<k of indices in Fin 6. -/
noncomputable def volSum (x : Fin 6 → Fin 3 → ℝ) : ℝ :=
  ∑ t ∈ (Finset.univ : Finset (Fin 6 × Fin 6 × Fin 6)).filter
      (fun t => t.1 < t.2.1 ∧ t.2.1 < t.2.2),
    |Matrix.det (Matrix.of ![x t.1, x t.2.1, x t.2.2])|

theorem main : ∀ x : Fin 6 → Fin 3 → ℝ,
    (∑ j : Fin 6, ∑ m : Fin 3, (x j m) ^ 2) = 3 →
    volSum x ≤ Real.sqrt (10 + 4 * Real.sqrt 5) := by
  sorry

end OMA.S_mo_507503
