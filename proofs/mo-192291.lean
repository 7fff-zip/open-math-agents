import OMAStatements.S_mo_192291

open Matrix OMA.S_mo_192291
open scoped Kronecker MatrixOrder

private lemma gram_factor {k : ℕ} {K : Matrix (Fin k) (Fin k) ℝ} (h : K.PosSemidef) :
    ∃ U : Matrix (Fin k) (Fin k) ℝ, K = U * Uᵀ := by
  obtain ⟨P, hP⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h.nonneg
  refine ⟨Pᵀ, ?_⟩
  simpa [Matrix.star_eq_conjTranspose] using hP

theorem OMA.solution : type_of% @OMA.S_mo_192291.main := by
  intro n m K₁ K₂ h₁ h₂
  obtain ⟨U₀, hU₀⟩ := gram_factor h₁
  obtain ⟨V₀, hV₀⟩ := gram_factor h₂
  refine ⟨⟨U₀, V₀, hU₀, hV₀⟩, ?_⟩
  intro r s U V hU hV w _
  dsimp only
  let Z := U ⊗ₖ V
  have hK : K₁ ⊗ₖ K₂ = Z * Zᵀ := by
    rw [hU, hV, Matrix.mul_kronecker_mul]
    rfl
  have hg : weightedGram U V w = (Zᵀ * diagonal w) * Z := by
    ext a b
    rw [Matrix.mul_apply]
    simp [weightedGram, Matrix.mul_diagonal, Z, Matrix.kronecker_apply]
  rw [hK, hg, Matrix.mul_assoc]
  refine ⟨Matrix.det_mul_add_one_comm _ _, fun h => ?_⟩
  simpa [Fintype.card_prod] using Matrix.charpoly_mul_comm_of_le Z (Zᵀ * diagonal w)
    (by simpa [Fintype.card_prod] using h)
