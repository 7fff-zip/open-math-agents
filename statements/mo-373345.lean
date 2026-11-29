import Mathlib

/-!
# Commutation between integrating and taking the minimal eigenvalue

Source: https://mathoverflow.net/questions/373345
Credit: @yhay81

Let `S = (f_ij)` be an `n × n` real symmetric matrix whose entries are functions
`f_ij ∈ L¹(ℝ^d, ℝ)`, and for `u ∈ L^∞(ℝ^d, ℝ)` let `∫ u S` be the matrix of the integrals
`∫ u f_ij`. The question notes that the condition

  `min σ (∫ u S) ≤ 0` for every `u ∈ L^∞(ℝ^d, ℝ)`

implies `min σ (S x) ≤ 0 ≤ max σ (S x)` for almost every `x`, and (as the first version of the
question asked, and as the answer and the current text discuss) asks whether the converse holds.
That converse is stated here.

For a real symmetric matrix `A`, `min σ (A) ≤ 0` holds exactly when `vᵀ A v ≤ 0` for some nonzero
vector `v`, and `0 ≤ max σ (A)` holds exactly when `0 ≤ wᵀ A w` for some nonzero `w` (Rayleigh
quotient). The eigenvalue conditions are written in this form. `u ∈ L^∞` is `MemLp u ∞`, and
`ℝ^d` is `Fin d → ℝ` with Lebesgue measure.

Not stated here: the request for an equivalent condition on `S` alone, which has no single
precise answer.
-/

namespace OMA.S_mo_373345

open MeasureTheory

/-- The matrix of the integrals `∫ u f_ij`. -/
noncomputable def intMat {n d : ℕ} (u : (Fin d → ℝ) → ℝ)
    (S : Fin n → Fin n → (Fin d → ℝ) → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => ∫ x, u x * S i j x

/-- If almost every `S x` has an eigenvalue `≤ 0` and an eigenvalue `≥ 0`, then for every
`u ∈ L^∞` the matrix `∫ u S` has an eigenvalue `≤ 0`. -/
theorem main :
    ∀ (n d : ℕ) (S : Fin n → Fin n → (Fin d → ℝ) → ℝ),
      (∀ i j, S i j = S j i) →
      (∀ i j, Integrable (S i j)) →
      (∀ᵐ x, (∃ v : Fin n → ℝ, v ≠ 0 ∧
          dotProduct v (Matrix.mulVec (Matrix.of fun i j => S i j x) v) ≤ 0) ∧
        (∃ w : Fin n → ℝ, w ≠ 0 ∧ 0 ≤ dotProduct w (Matrix.mulVec (Matrix.of fun i j => S i j x) w))) →
      ∀ u : (Fin d → ℝ) → ℝ, MemLp u ⊤ →
        ∃ v : Fin n → ℝ, v ≠ 0 ∧ dotProduct v (Matrix.mulVec (intMat u S) v) ≤ 0 := by
  sorry

end OMA.S_mo_373345
