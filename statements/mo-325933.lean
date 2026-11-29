import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Generalized eigen property of a matrix

Source: https://mathoverflow.net/questions/325933
Credit: @marcusbuffett

The field is complex, as in the question about unitary matrices. A nonzero
kernel vector gives a coordinate parametrization of the singular diagonal
perturbations. A pair of matrices with identical characteristic polynomials
and ordinary eigenspaces shows that those spectral data alone are insufficient
for arbitrary invertible matrices. The last clause restricts the
parametrization to the unit-modulus diagonal entries.
-/

open Matrix

namespace OMA.S_mo_325933

def S {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (d : Fin n → ℂ) : Prop :=
  (diagonal d - A).det = 0

theorem main :
    (∀ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (d : Fin n → ℂ),
      A.det ≠ 0 → (S A d ↔ ∃ v : Fin n → ℂ, v ≠ 0 ∧
        ∀ i, if v i = 0 then (A *ᵥ v) i = 0 else d i = (A *ᵥ v) i / v i)) ∧
    (∃ (A B : Matrix (Fin 2) (Fin 2) ℂ) (d : Fin 2 → ℂ),
      A.det ≠ 0 ∧ B.det ≠ 0 ∧ A.charpoly = B.charpoly ∧
      (∀ (eigenvalue : ℂ) (v : Fin 2 → ℂ), A *ᵥ v = eigenvalue • v ↔ B *ᵥ v = eigenvalue • v) ∧
      S A d ∧ ¬ S B d) ∧
    (∀ {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ) (d : Fin n → ℂ),
      (S (U : Matrix (Fin n) (Fin n) ℂ) d ∧ ∀ i, ‖d i‖ = 1) ↔
        ∃ v : Fin n → ℂ, v ≠ 0 ∧
          (∀ i, ‖((U : Matrix (Fin n) (Fin n) ℂ) *ᵥ v) i‖ = ‖v i‖) ∧
          ∀ i, if v i = 0 then ‖d i‖ = 1
            else d i = ((U : Matrix (Fin n) (Fin n) ℂ) *ᵥ v) i / v i) := by
  sorry

end OMA.S_mo_325933
