import Mathlib

/-!
# Characterization of spacelike simplices in Minkowski space `ℝ^{1, d}`

Source: https://mathoverflow.net/questions/508775

Let `ℝ^{1, d}` be `(1 + d)`-dimensional Minkowski space with indefinite bilinear form
`η(u, v) = -u₀ v₀ + ∑_{i=1}^d uᵢ vᵢ` of signature `(-, +, …, +)`. Given vertices
`x₀, …, xₘ ∈ ℝ^{1, d}`, their convex hull `Δ = conv{x₀, …, xₘ}` is spacelike
(`∀ u v ∈ Δ, η(u - v, u - v) ≥ 0`) if and only if the `m × m` Minkowski Gram matrix
`Gᵢⱼ = η(x_{i+1} - x₀, x_{j+1} - x₀)` of edge vectors from `x₀` is positive semidefinite.
-/

namespace OMA.S_mo_508775

/-- Minkowski bilinear form on `ℝ^{1, d}` with signature `(-, +, …, +)`. -/
def minkowski {d : ℕ} (u v : Fin (d + 1) → ℝ) : ℝ :=
  -(u 0 * v 0) + ∑ i : Fin d, u i.succ * v i.succ

/-- The Minkowski Gram matrix of the edge vectors `x_{i+1} - x₀`. -/
def edgeGram {d m : ℕ} (x : Fin (m + 1) → Fin (d + 1) → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j => minkowski (x i.succ - x 0) (x j.succ - x 0)

theorem main : ∀ (d m : ℕ) (x : Fin (m + 1) → Fin (d + 1) → ℝ),
    (∀ u ∈ convexHull ℝ (Set.range x), ∀ v ∈ convexHull ℝ (Set.range x),
      0 ≤ minkowski (u - v) (u - v)) ↔
    (edgeGram x).PosSemidef := by
  sorry

end OMA.S_mo_508775
