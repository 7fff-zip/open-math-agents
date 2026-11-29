import OMAStatements.S_mo_122662
import Mathlib

open scoped Matrix

namespace OMA.P_mo_122662

private theorem offDiag {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.PosDef)
    {i j : Fin n} (hij : i ≠ j) : B i j < max (B i i) (B j j) := by
  let u : Fin n → ℝ := Pi.single i 1 - Pi.single j 1
  have hu : u ≠ 0 := by
    intro h
    have := congrFun h i
    simp [u, Pi.single_eq_of_ne hij] at this
  have hform := hB.dotProduct_mulVec_pos hu
  have hSymm : B j i = B i j := by
    simpa using congrFun (congrFun hB.1.eq i) j
  simp only [star_trivial, u, Matrix.mulVec_sub, sub_dotProduct, single_dotProduct,
    one_mul, Matrix.mulVec_single_one, Pi.sub_apply, Matrix.col_apply] at hform
  have hi := le_max_left (B i i) (B j j)
  have hj := le_max_right (B i i) (B j j)
  linarith

theorem main : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ), A.PosDef →
    (∀ i j, i ≠ j → A i j ≤ 0) →
    (∀ i j, i ≠ j → A⁻¹ i j < max (A⁻¹ i i) (A⁻¹ j j)) ∧
    (∀ k, ∃ A' : Matrix (Fin n) (Fin n) ℝ,
      A'.PosDef ∧
      (∀ i j, 0 < A' i j ↔ 0 < A i j) ∧
      (∀ i j, A' i j < 0 ↔ A i j < 0) ∧
      (∀ i j, (i, j) ≠ (k, k) → A'⁻¹ i j < A'⁻¹ k k)) := by
  intro n A hA _
  have hB := hA.inv
  refine ⟨fun _ _ hij => offDiag hB hij, ?_⟩
  intro k
  let a : Fin n → ℝ := fun i => if i = k then 2 else 1
  let w : Fin n → ℝ := fun i => √(A⁻¹ i i) / a i
  let D := Matrix.diagonal w
  let A' := D * A * D
  have ha (i : Fin n) : 0 < a i := by simp [a]; split <;> norm_num
  have hw (i : Fin n) : 0 < w i :=
    div_pos (Real.sqrt_pos.2 hB.diag_pos) (ha i)
  have hDet : D.det ≠ 0 := by
    rw [Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.2 (fun i _ => (hw i).ne')
  have hUnit : IsUnit D :=
    (Matrix.isUnit_iff_isUnit_det D).2 (isUnit_iff_ne_zero.2 hDet)
  have hA' : A'.PosDef := by
    have hD : Dᴴ = D := by
      simp [D]
    simpa only [hD, A'] using hA.conjTranspose_mul_mul_same
      (Matrix.mulVec_injective_of_isUnit hUnit)
  have hEntry (i j : Fin n) : A' i j = w i * A i j * w j := by
    simp [A', D, Matrix.diagonal_mul, Matrix.mul_diagonal]
  have hDInv : D⁻¹ = Matrix.diagonal (fun i => (w i)⁻¹) := by
    apply Matrix.inv_eq_right_inv
    rw [show D = Matrix.diagonal w from rfl, Matrix.diagonal_mul_diagonal]
    simp [(hw _).ne']
  have hDiag (i : Fin n) : A'⁻¹ i i = (a i) ^ 2 := by
    have hs : √(A⁻¹ i i) ≠ 0 := (Real.sqrt_pos.2 hB.diag_pos).ne'
    have hSq : (√(A⁻¹ i i)) ^ 2 = A⁻¹ i i := Real.sq_sqrt hB.diag_pos.le
    simp only [A', Matrix.mul_inv_rev, hDInv, Matrix.diagonal_mul, Matrix.mul_diagonal]
    rw [← hSq]
    dsimp [w]
    field_simp [hs]
  have hDiagLt (i : Fin n) (hi : i ≠ k) : A'⁻¹ i i < A'⁻¹ k k := by
    rw [hDiag, hDiag]
    norm_num [a, hi]
  refine ⟨A', hA', ?_, ?_, ?_⟩
  · intro i j
    rw [hEntry, mul_pos_iff_of_pos_right (hw j), mul_pos_iff_of_pos_left (hw i)]
  · intro i j
    have hNonneg : 0 ≤ A' i j ↔ 0 ≤ A i j := by
      rw [hEntry, mul_nonneg_iff_of_pos_right (hw j), mul_nonneg_iff_of_pos_left (hw i)]
    simpa only [not_le] using not_congr hNonneg
  · intro i j hne
    by_cases hij : i = j
    · subst j
      exact hDiagLt i (fun hi => hne (by simp [hi]))
    · apply (offDiag hA'.inv hij).trans_le
      apply max_le
      · by_cases hi : i = k
        · simp [hi]
        · exact (hDiagLt i hi).le
      · by_cases hj : j = k
        · simp [hj]
        · exact (hDiagLt j hj).le

end OMA.P_mo_122662

theorem OMA.solution : type_of% @OMA.S_mo_122662.main :=
  OMA.P_mo_122662.main
