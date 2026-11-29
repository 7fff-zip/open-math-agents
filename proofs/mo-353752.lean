import OMAStatements.S_mo_353752
import Mathlib

namespace OMA.P353752

open OMA.S_mo_353752

abbrev Mat := Matrix (Fin 2) (Fin 2) ℂ

noncomputable def E0 : Submodule ℂ Mat := Submodule.span ℂ {1}

theorem opNorm_smul_one (c : ℂ) : opNorm (c • (1 : Mat)) = ‖c‖ := by
  simp [opNorm, norm_smul]

theorem det_key (A : Mat) (c : ℂ) : (1 - A * (c • 1)).det =
    (1 - c * A 0 0) * (1 - c * A 1 1) - (c * A 0 1) * (c * A 1 0) := by
  rw [Matrix.det_fin_two]
  simp [Matrix.sub_apply]

theorem set_eq (A : Mat) : {r : ℝ | ∃ X ∈ E0, opNorm X = r ∧ (1 - A * X).det = 0} =
    {r : ℝ | ∃ c : ℂ, ‖c‖ = r ∧
      (1 - c * A 0 0) * (1 - c * A 1 1) - (c * A 0 1) * (c * A 1 0) = 0} := by
  ext r
  simp only [Set.mem_ofPred_eq, E0, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨X, ⟨c, rfl⟩, h1, h2⟩
    exact ⟨c, by rw [← opNorm_smul_one]; exact h1, by rw [← det_key]; exact h2⟩
  · rintro ⟨c, h1, h2⟩
    exact ⟨c • 1, ⟨c, rfl⟩, by rw [opNorm_smul_one]; exact h1, by rw [det_key]; exact h2⟩

noncomputable def A0 : Mat := !![1 / 10, 1; 0, 1 / 10]
noncomputable def B0 : Mat := !![1 / 10, 0; 1, 1 / 10]

theorem mu_A : mu E0 A0 = 1 / 10 := by
  rw [mu, set_eq]
  have : {r : ℝ | ∃ c : ℂ, ‖c‖ = r ∧
      (1 - c * A0 0 0) * (1 - c * A0 1 1) - (c * A0 0 1) * (c * A0 1 0) = 0} = {10} := by
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, A0]
    simp
    constructor
    · rintro ⟨c, rfl, h⟩
      have : c = 10 := by linear_combination (-10 : ℂ) * h
      subst this
      norm_num
    · rintro rfl
      exact ⟨10, by norm_num, by norm_num⟩
  rw [this, csInf_singleton]

theorem mu_B : mu E0 B0 = 1 / 10 := by
  rw [mu, set_eq]
  have : {r : ℝ | ∃ c : ℂ, ‖c‖ = r ∧
      (1 - c * B0 0 0) * (1 - c * B0 1 1) - (c * B0 0 1) * (c * B0 1 0) = 0} = {10} := by
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, B0]
    simp
    constructor
    · rintro ⟨c, rfl, h⟩
      have : c = 10 := by linear_combination (-10 : ℂ) * h
      subst this
      norm_num
    · rintro rfl
      exact ⟨10, by norm_num, by norm_num⟩
  rw [this, csInf_singleton]

theorem mu_AB : mu E0 (A0 + B0) = 6 / 5 := by
  rw [mu, set_eq]
  have hl : IsLeast {r : ℝ | ∃ c : ℂ, ‖c‖ = r ∧
      (1 - c * (A0 + B0) 0 0) * (1 - c * (A0 + B0) 1 1)
        - (c * (A0 + B0) 0 1) * (c * (A0 + B0) 1 0) = 0} (5 / 6) := by
    simp only [A0, B0]
    constructor
    · refine ⟨5 / 6, by norm_num, ?_⟩
      simp
      norm_num
    · rintro r ⟨c, rfl, h⟩
      simp at h
      have hf : (c - 5 / 6) * (c + 5 / 4) = 0 := by linear_combination (-25 / 24 : ℂ) * h
      rcases mul_eq_zero.mp hf with h1 | h1
      · have : c = 5 / 6 := by linear_combination h1
        subst this
        norm_num
      · have : c = -(5 / 4) := by linear_combination h1
        subst this
        rw [norm_neg]
        norm_num
  rw [hl.csInf_eq]
  norm_num

end OMA.P353752

/-- E = scalar matrices (mu_E = spectral radius), A = [[1/10,1],[0,1/10]], B = transpose:
mu(A + B) = 6/5 > 1/10 + 1/10. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_353752.main) := by
  intro h
  have := h 2 OMA.P353752.E0 OMA.P353752.A0 OMA.P353752.B0
  rw [OMA.P353752.mu_AB, OMA.P353752.mu_A, OMA.P353752.mu_B] at this
  norm_num at this
