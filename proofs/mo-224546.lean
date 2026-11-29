import OMAStatements.S_mo_224546

open Matrix OMA.S_mo_224546
open scoped MatrixOrder Matrix.Norms.L2Operator

private lemma symmetric_diagonalizable {ι : Type} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.IsHermitian) : Diagonalizable M := by
  let U : (Matrix ι ι ℝ)ˣ := (unitarySubgroupUnitsEquiv.symm hM.eigenvectorUnitary).val
  have hdiag : M = (↑U : Matrix ι ι ℝ) * diagonal hM.eigenvalues * (↑(U⁻¹) : Matrix ι ι ℝ) := by
    simpa [U, Unitary.conjStarAlgAut_apply, val_inv_unitarySubgroupUnitsEquiv_symm_apply_coe]
      using hM.spectral_theorem
  refine ⟨U⁻¹, hM.eigenvalues, ?_⟩
  nth_rw 1 [hdiag]
  calc
    _ = ((↑(U⁻¹) : Matrix ι ι ℝ) * (↑U : Matrix ι ι ℝ)) * diagonal hM.eigenvalues * (↑(U⁻¹) : Matrix ι ι ℝ) := by
      noncomm_ring
    _ = _ := by simp

private lemma diagonalizable_iff_gram {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) :
    Diagonalizable M ↔ ∃ H : Matrix ι ι ℝ, H.PosDef ∧ H * M = M.transpose * H := by
  constructor
  · rintro ⟨S, d, hS⟩
    let A : Matrix ι ι ℝ := ↑S
    have ha : A * M = diagonal d * A := hS
    have ht : M.transpose * A.transpose = A.transpose * diagonal d := by
      simpa [transpose_mul] using congrArg Matrix.transpose ha
    refine ⟨A.transpose * A, ?_, ?_⟩
    · rw [← conjTranspose_eq_transpose_of_trivial]
      exact PosDef.conjTranspose_mul_self _ (mulVec_injective_iff_isUnit.mpr S.isUnit)
    · calc
        A.transpose * A * M = A.transpose * (A * M) := mul_assoc _ _ _
        _ = A.transpose * (diagonal d * A) := by rw [ha]
        _ = (A.transpose * diagonal d) * A := (mul_assoc _ _ _).symm
        _ = (M.transpose * A.transpose) * A := by rw [ht]
        _ = M.transpose * (A.transpose * A) := mul_assoc _ _ _
  · rintro ⟨H, hp, heq⟩
    obtain ⟨K, hK⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hp.posSemidef.nonneg
    rw [Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at hK
    have hprod : IsUnit (K.transpose * K) := hK ▸ hp.isUnit
    have hk : IsUnit K := isUnit_of_mul_isUnit_right hprod
    let S := hk.unit
    let A : Matrix ι ι ℝ := ↑S
    let Ainv : Matrix ι ι ℝ := ↑(S⁻¹)
    have hA : A = K := hk.unit_spec
    have hAunit : A * Ainv = 1 := by simp [A, Ainv]
    have hAunit' : Ainv * A = 1 := by simp [A, Ainv]
    have hATunit : Ainv.transpose * A.transpose = 1 := by
      simpa [transpose_mul] using congrArg Matrix.transpose hAunit
    have hH : H = A.transpose * A := by simpa only [hA] using hK
    let T := A * M * Ainv
    have hT : T.IsHermitian := by
      rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]
      calc
        T.transpose = Ainv.transpose * (M.transpose * H) * Ainv := by
          dsimp only [T]
          rw [transpose_mul, transpose_mul, hH]
          simp [mul_assoc, hAunit]
        _ = Ainv.transpose * (H * M) * Ainv := by rw [heq]
        _ = T := by
          dsimp only [T]
          rw [hH]
          calc
            _ = (Ainv.transpose * A.transpose) * (A * M) * Ainv := by noncomm_ring
            _ = _ := by rw [hATunit, one_mul]
    obtain ⟨U, d, hU⟩ := symmetric_diagonalizable hT
    have ht : T * A = A * M := by simp [T, mul_assoc, hAunit']
    refine ⟨U * S, d, ?_⟩
    change ((↑U : Matrix ι ι ℝ) * A) * M = diagonal d * ((↑U : Matrix ι ι ℝ) * A)
    rw [mul_assoc, ← ht, ← mul_assoc, hU, mul_assoc]

theorem OMA.solution : type_of% @OMA.S_mo_224546.main := by
  intro m n a d B
  dsimp only
  let D₁ := diagonal a
  let D₂ := diagonal d
  let M := fromBlocks D₁ B (-B.transpose) D₂
  have ht : M.transpose = fromBlocks D₁ (-B) B.transpose D₂ := by
    simp [M, D₁, D₂, fromBlocks_transpose]
  have hblocks (P : Matrix (Fin m) (Fin m) ℝ) (R : Matrix (Fin m) (Fin n) ℝ)
      (Q : Matrix (Fin n) (Fin n) ℝ) :
      fromBlocks P R R.transpose Q * M = M.transpose * fromBlocks P R R.transpose Q ↔
        P * D₁ - R * B.transpose = D₁ * P - B * R.transpose ∧
        P * B + R * D₂ = D₁ * R - B * Q ∧
        R.transpose * D₁ - Q * B.transpose = B.transpose * P + D₂ * R.transpose ∧
        R.transpose * B + Q * D₂ = B.transpose * R + D₂ * Q := by
    rw [ht]
    simp [M, fromBlocks_multiply, fromBlocks_inj, sub_eq_add_neg]
  change Diagonalizable M ↔ _
  rw [diagonalizable_iff_gram]
  constructor
  · rintro ⟨H, hp, h⟩
    have hherm : H.conjTranspose = H := hp.isHermitian
    have htrans : H.transpose = H := by
      simpa only [conjTranspose_eq_transpose_of_trivial] using hherm
    have h21 : H.toBlocks₁₂.transpose = H.toBlocks₂₁ := by
      exact congrArg Matrix.toBlocks₂₁ htrans
    have hH : fromBlocks H.toBlocks₁₁ H.toBlocks₁₂ H.toBlocks₁₂.transpose H.toBlocks₂₂ = H := by
      rw [h21, fromBlocks_toBlocks]
    refine ⟨H.toBlocks₁₁, H.toBlocks₁₂, H.toBlocks₂₂, ?_, (hblocks _ _ _).mp ?_⟩
    · rwa [hH]
    · rwa [hH]
  · rintro ⟨P, R, Q, hp, h⟩
    exact ⟨fromBlocks P R R.transpose Q, hp, (hblocks P R Q).mpr h⟩
