import Mathlib

/-!
# The Perron root alone gives no bound on the Perron vector ratio

Source: https://mathoverflow.net/questions/98025

Even for positive two-by-two matrices with fixed Perron root 1, the ratio
of the larger to smaller entries of a positive Perron vector is unbounded.
The complex eigenvalues of the constructed matrices are confined to 0 and 1.
-/

open scoped Matrix

namespace OMA.S_mo_98025

theorem main :
    ∀ B : ℝ, ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ),
      (∀ i j, 0 < A i j) ∧ (∀ i, 0 < v i) ∧ A *ᵥ v = v ∧
      v 1 ≤ v 0 ∧ B < v 0 / v 1 ∧
      (∀ (z : ℂ) (w : Fin 2 → ℂ), w ≠ 0 →
        A.map (algebraMap ℝ ℂ) *ᵥ w = z • w → z = 0 ∨ z = 1) := by
  sorry

end OMA.S_mo_98025
