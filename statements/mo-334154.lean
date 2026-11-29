import Mathlib

/-!
# Eigenvalues of cyclic stochastic matrices lie in an ellipse

Source: https://mathoverflow.net/questions/334154
Credit: @max-otc

Conjecture: for the n×n cyclic column-stochastic matrix M with M_{i,i+1} = a_{i+1}, M_{i+1,i} = b_i (cyclically), all a_i, b_i > 0 and a_i + b_i = 1, every complex eigenvalue λ satisfies (Re λ)^2 + (Im λ)^2 / (tanh p)^2 ≤ 1, where p = (1/2) ln (geomean a / geomean b).
Conventions: indices are 0-based (Fin n), n ≥ 3 so that the matrix shape is well defined. The inequality is stated multiplied by (tanh p)^2, which is the same for p ≠ 0 and gives Im λ = 0 for p = 0. It is invariant under p ↦ -p, so the swap a ↔ b when p < 0 is automatic.
-/

namespace OMA.S_mo_334154

/-- The cyclic matrix: entry (i,j) is a j if j = i+1 (mod n), b j if i = j+1 (mod n), else 0. -/
noncomputable def cycMat (n : ℕ) (a b : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if j.val = (i.val + 1) % n then a j
    else if i.val = (j.val + 1) % n then b j else 0

/-- p = (1/2) ln ( (∏ a)^(1/n) / (∏ b)^(1/n) ). -/
noncomputable def pPar (n : ℕ) (a b : Fin n → ℝ) : ℝ :=
  (1 / 2) * Real.log
    ((∏ i, a i) ^ ((1 : ℝ) / n) / (∏ i, b i) ^ ((1 : ℝ) / n))

theorem main : ∀ n : ℕ, 3 ≤ n → ∀ a b : Fin n → ℝ,
    (∀ i, 0 < a i ∧ 0 < b i ∧ a i + b i = 1) →
    ∀ lam : ℂ, lam ∈ spectrum ℂ ((cycMat n a b).map (algebraMap ℝ ℂ)) →
      lam.re ^ 2 * (Real.tanh (pPar n a b)) ^ 2 + lam.im ^ 2
        ≤ (Real.tanh (pPar n a b)) ^ 2 := by
  sorry

end OMA.S_mo_334154
