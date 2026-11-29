import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Data.Rat.Lemmas

/-!
# Deterministic rectangular matrices with every full-width row minor invertible

A rational matrix suffices for the deterministic part of MathOverflow 126621.
Taking n to be an integer multiple of m gives linear growth and makes the row
selection size equal to the number of columns.

Source: https://mathoverflow.net/questions/126621
-/

namespace OMA.S_mo_126621

theorem main : ∀ (m n : ℕ), m < n →
    ∃ A : Matrix (Fin n) (Fin m) ℚ, ∀ rows : Fin m ↪ Fin n,
      (A.submatrix rows id).det ≠ 0 := by
  sorry

end OMA.S_mo_126621
