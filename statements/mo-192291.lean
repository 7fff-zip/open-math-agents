import Mathlib

open Matrix
open scoped Kronecker BigOperators

namespace OMA.S_mo_192291

noncomputable def weightedGram {n m r s : ℕ}
    (U : Matrix (Fin n) (Fin r) ℝ) (V : Matrix (Fin m) (Fin s) ℝ)
    (w : Fin n × Fin m → ℝ) : Matrix (Fin r × Fin s) (Fin r × Fin s) ℝ :=
  Matrix.of fun a b => ∑ i : Fin n × Fin m,
    U i.1 a.1 * V i.2 a.2 * w i * (U i.1 b.1 * V i.2 b.2)

-- Source https://mathoverflow.net/questions/192291.
-- Compute using rows of the two separate factors and the diagonal weights.
-- A rectangular Gram factorization can also reduce the eigenvalue problem.
theorem main : ∀ (n m : ℕ) (K₁ : Matrix (Fin n) (Fin n) ℝ)
    (K₂ : Matrix (Fin m) (Fin m) ℝ), K₁.PosSemidef → K₂.PosSemidef →
    (∃ (U : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin m) (Fin m) ℝ),
      K₁ = U * Uᵀ ∧ K₂ = V * Vᵀ) ∧
    ∀ (r s : ℕ) (U : Matrix (Fin n) (Fin r) ℝ) (V : Matrix (Fin m) (Fin s) ℝ),
      K₁ = U * Uᵀ → K₂ = V * Vᵀ → ∀ (w : Fin n × Fin m → ℝ),
        (∀ i, 0 < w i) →
        let B := (K₁ ⊗ₖ K₂) * diagonal w
        let H := weightedGram U V w
        (B + 1).det = (H + 1).det ∧
          (r * s ≤ n * m → B.charpoly = Polynomial.X ^ (n * m - r * s) * H.charpoly) := by sorry

end OMA.S_mo_192291
