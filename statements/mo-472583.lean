import Mathlib

/-!
# The shortest 6-link polygonal chain through the vertices of a cube

Source: https://mathoverflow.net/questions/472583
Credit: @jarrettbranch

A minimum-link polygonal chain visiting the `8` vertices of the unit cube `{0,1}^3` has `6` line
segments. The asker finds such a chain of total Euclidean length `11.105…` and asks: *Can we prove
that the minimum total length achievable (under the given constraints) cannot fall below
`11.105`?*

Conventions:
* A `6`-link chain is a sequence of points `v_0, …, v_6 ∈ ℝ^3`; it visits a point if the point lies
  on one of the closed segments `[v_i, v_{i+1}]`. Its length is `Σ_{i<6} ‖v_{i+1} - v_i‖`.
* Points are in `EuclideanSpace ℝ (Fin 3)`; the cube vertices are the points with coordinates in
  `{0, 1}`.
* `main` states that every `6`-link chain visiting all `8` vertices has length `≥ 11.105`.
-/

namespace OMA.S_mo_472583

/-- The lower bound of mo-472583. -/
theorem main : ∀ v : Fin 7 → EuclideanSpace ℝ (Fin 3),
    (∀ c : Fin 3 → Bool, ∃ i : Fin 6,
      (WithLp.equiv 2 (Fin 3 → ℝ)).symm (fun j => if c j then 1 else 0) ∈
        segment ℝ (v i.castSucc) (v i.succ)) →
    (11.105 : ℝ) ≤ ∑ i : Fin 6, dist (v i.succ) (v i.castSucc) := by
  sorry

end OMA.S_mo_472583
