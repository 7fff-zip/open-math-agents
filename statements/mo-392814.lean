import Mathlib

/-!
# Singular values before and after row normalization
Source: https://mathoverflow.net/questions/392814

The eigenvalues of a transpose Gram matrix are squared singular values,
including any extra zeros. The example has nonzero rows throughout.
-/

open Matrix

namespace OMA.S_mo_392814

noncomputable def rowNorm {n d : ℕ} (P : Matrix (Fin n) (Fin d) ℝ) (i : Fin n) : ℝ :=
  Real.sqrt (∑ j, P i j ^ 2)

noncomputable def normalizeRows {n d : ℕ} (P : Matrix (Fin n) (Fin d) ℝ) :
    Matrix (Fin n) (Fin d) ℝ :=
  fun i j ↦ P i j / rowNorm P i

theorem main :
    (∀ (n d : ℕ) (P : Matrix (Fin n) (Fin d) ℝ), (∀ i, 0 < rowNorm P i) →
      (normalizeRows P).transpose * normalizeRows P =
        P.transpose * diagonal (fun i ↦ ((rowNorm P i)⁻¹) ^ 2) * P) ∧
    (∃ P Q : Matrix (Fin 2) (Fin 2) ℝ,
      (∀ i, 0 < rowNorm P i ∧ 0 < rowNorm Q i) ∧
      P.transpose * P = Q.transpose * Q ∧
      ((normalizeRows P).transpose * normalizeRows P).det ≠
        ((normalizeRows Q).transpose * normalizeRows Q).det) := by sorry

end OMA.S_mo_392814
