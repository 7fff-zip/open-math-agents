import OMAStatements.S_mo_282394

open Matrix

namespace OMA.P_mo_282394

/-- A matrix with more than four rows and four columns cannot have pairwise orthogonal rows
of the same nonzero length: A Aᵀ has rank at most 4. -/
lemma tall_gram_ne_scalar {m : ℕ} (hm : 4 < m) (A : Matrix (Fin m) (Fin 4) ℝ) (c : ℝ)
    (hc : c ≠ 0) (h : A * Aᵀ = c • (1 : Matrix (Fin m) (Fin m) ℝ)) : False := by
  have h1 : (c⁻¹ • A) * Aᵀ = 1 := by
    rw [Matrix.smul_mul, h, smul_smul, inv_mul_cancel₀ hc, one_smul]
  have h2 := Matrix.rank_mul_le_left (c⁻¹ • A) Aᵀ
  rw [h1, Matrix.rank_one, Fintype.card_fin] at h2
  have h3 := Matrix.rank_le_card_width (c⁻¹ • A)
  rw [Fintype.card_fin] at h3
  omega

/-- The Sylvester Hadamard matrix of order 4 from the question. -/
def S4 : Matrix (Fin 4) (Fin 4) ℝ := !![1, 1, 1, 1; 1, 1, -1, -1; 1, -1, 1, -1; 1, -1, -1, 1]

lemma S4_symm : S4ᵀ = S4 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [S4]

lemma S4_entries (i j : Fin 4) : S4 i j = 1 ∨ S4 i j = -1 := by
  fin_cases i <;> fin_cases j <;> simp [S4]

lemma S4_sq : S4 * S4 = (4 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [S4, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num

lemma part1 : ∃ (H : Matrix (Fin 4) (Fin 4) ℝ) (A : Matrix (Fin 4) (Fin 4) ℝ)
        (B : Matrix (Fin 4) (Fin 4) ℝ),
        H.IsSymm ∧ S_mo_282394.IsHadamard H ∧ (∀ i j, A i j = 1 ∨ A i j = -1) ∧
        (∀ j, A 0 j = 1) ∧
        B.IsSymm ∧ (∀ i j, B i j = 1 ∨ B i j = -1) ∧
        S_mo_282394.ExtensionEquations 2 H A B ∧
        S_mo_282394.IsHadamard (fromBlocks H A Aᵀ B) := by
  refine ⟨S4, S4, -S4, S4_symm, ⟨S4_entries, ?_⟩, S4_entries, ?_, ?_, ?_, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [S4_symm, S4_sq]; simp
  · intro j; fin_cases j <;> simp [S4]
  · show (-S4)ᵀ = -S4
    rw [Matrix.transpose_neg, S4_symm]
  · intro i j
    rcases S4_entries i j with h | h <;> simp [h]
  · show S4 * S4ᵀ = (4 : ℝ) • 1
    rw [S4_symm, S4_sq]
  · rw [Matrix.mul_neg, add_neg_cancel]
  · show S4ᵀ * S4 + -S4 * -S4 = ((4 : ℝ) * (2 : ℕ)) • 1
    rw [S4_symm, neg_mul_neg, S4_sq, ← add_smul]
    norm_num
  · rintro (i | i) (j | j)
    · exact S4_entries i j
    · exact S4_entries i j
    · simp only [fromBlocks_apply₂₁, Matrix.transpose_apply]
      exact S4_entries j i
    · rcases S4_entries i j with h | h <;> simp [h]
  · rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.transpose_transpose,
      Matrix.transpose_neg, S4_symm, Matrix.mul_neg, Matrix.neg_mul, neg_mul_neg, S4_sq]
    rw [Fintype.card_sum, Fintype.card_fin, ← Matrix.fromBlocks_one, Matrix.fromBlocks_smul]
    simp only [smul_zero, add_neg_cancel, ← add_smul]
    norm_num

lemma part2 : ∀ n : ℕ, 3 ≤ n → ∀ (H : Matrix (Fin (4 * n - 4)) (Fin (4 * n - 4)) ℝ)
    (A : Matrix (Fin (4 * n - 4)) (Fin 4) ℝ) (B : Matrix (Fin 4) (Fin 4) ℝ),
    ¬ S_mo_282394.ExtensionEquations n H A B := by
  intro n hn H A B h
  exact tall_gram_ne_scalar (by omega) A 4 (by norm_num) h.1

lemma part3 : ∀ n : ℕ, 3 ≤ n → ∀ (H : Matrix (Fin (4 * n - 4)) (Fin (4 * n - 4)) ℝ)
    (A : Matrix (Fin (4 * n - 4)) (Fin 4) ℝ) (C : Matrix (Fin 4) (Fin (4 * n - 4)) ℝ)
    (B : Matrix (Fin 4) (Fin 4) ℝ),
    S_mo_282394.IsHadamard H → ¬ S_mo_282394.IsHadamard (fromBlocks H A C B) := by
  intro n hn H A C B hH hM
  have key := congrArg Matrix.toBlocks₁₁ hM.2
  rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.toBlocks_fromBlocks₁₁,
    hH.2, Fintype.card_sum, ← Matrix.fromBlocks_one, Matrix.fromBlocks_smul,
    Matrix.toBlocks_fromBlocks₁₁, Nat.cast_add, add_smul] at key
  have hA : A * Aᵀ = (4 : ℝ) • (1 : Matrix (Fin (4 * n - 4)) (Fin (4 * n - 4)) ℝ) := by
    have := add_left_cancel key
    simpa using this
  exact tall_gram_ne_scalar (by omega) A 4 (by norm_num) hA

end OMA.P_mo_282394

theorem OMA.solution : type_of% @OMA.S_mo_282394.main :=
  ⟨OMA.P_mo_282394.part1, OMA.P_mo_282394.part2, OMA.P_mo_282394.part3⟩
