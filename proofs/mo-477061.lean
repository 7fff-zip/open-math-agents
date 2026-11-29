import OMAStatements.S_mo_477061
import Mathlib

namespace OMA.P477061

open Complex
open scoped Matrix.Norms.L2Operator

/-- The branch of the argument with values in `[0, 2π)`. -/
noncomputable def g (z : ℂ) : ℂ := ((toIcoMod Real.two_pi_pos 0 (arg z) : ℝ) : ℂ)

lemma g_exp (r : ℝ) (hr : r ∈ Set.Ico 0 (2 * Real.pi)) : g (exp (I * r)) = r := by
  unfold g
  rw [mul_comm I, arg_exp_mul_I, toIcoMod_toIocMod]
  congr 1
  rw [toIcoMod_eq_self]
  simpa using hr

lemma exp_g (y : ℂ) (hy : ‖y‖ = 1) : exp (I * g y) = y := by
  unfold g
  have h := norm_mul_exp_arg_mul_I y
  rw [hy] at h
  simp only [ofReal_one, one_mul] at h
  conv_rhs => rw [← h]
  have : toIcoMod Real.two_pi_pos 0 (arg y) =
      arg y - toIcoDiv Real.two_pi_pos 0 (arg y) • (2 * Real.pi) := rfl
  rw [this]
  rw [Complex.exp_eq_exp_iff_exists_int]
  refine ⟨-(toIcoDiv Real.two_pi_pos 0 (arg y)), ?_⟩
  simp only [zsmul_eq_mul]
  push_cast
  ring


variable {n : ℕ}

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

lemma g_cont (U : Mat n) : ContinuousOn g (spectrum ℂ U) :=
  (Matrix.finite_spectrum U).continuousOn g

lemma isSA_cfc_g (U : Mat n) : IsSelfAdjoint (cfc g U) := by
  have : g = (ofReal ∘ fun z => toIcoMod Real.two_pi_pos 0 (arg z)) := rfl
  rw [isSelfAdjoint_iff, ← cfc_star]
  congr 1
  funext z
  simp [g]

lemma exp_mem (H : Mat n) (hH : IsSelfAdjoint H) :
    NormedSpace.exp (I • H) ∈ Matrix.unitaryGroup (Fin n) ℂ :=
  (selfAdjoint.expUnitary (⟨H, hH⟩ : selfAdjoint (Mat n))).2

lemma exp_cfc_g (U : Mat n) (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ) :
    NormedSpace.exp (I • cfc g U) = U := by
  have hc := g_cont U
  rw [← CFC.exp_eq_normedSpace_exp (𝕜 := ℂ), ← cfc_comp_smul .., ← cfc_comp' ..]
  conv_rhs => rw [← cfc_id' ℂ U]
  refine cfc_congr fun y hy ↦ ?_
  have hy₁ : ‖y‖ = 1 := spectrum.norm_eq_one_of_unitary hU hy
  simpa [← exp_eq_exp_ℂ, smul_eq_mul] using exp_g y hy₁

lemma spec_cfc_g (U : Mat n) (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ) :
    spectrum ℝ (cfc g U) ⊆ Set.Ico 0 (2 * Real.pi) := by
  have hN : IsStarNormal U := ⟨by
    rw [Commute, SemiconjBy, Unitary.star_mul_self_of_mem hU, Unitary.mul_star_self_of_mem hU]⟩
  intro r hr
  rw [← spectrum.preimage_algebraMap ℂ] at hr
  simp only [Set.mem_preimage] at hr
  rw [cfc_map_spectrum g U (hf := g_cont U)] at hr
  obtain ⟨z, -, hz⟩ := hr
  simp only [g, Complex.coe_algebraMap, ofReal_inj] at hz
  rw [← hz]
  simpa using toIcoMod_mem_Ico Real.two_pi_pos 0 (arg z)

lemma uniq (U K : Mat n) (hK : IsSelfAdjoint K) (hKs : spectrum ℝ K ⊆ Set.Ico 0 (2 * Real.pi))
    (hKU : NormedSpace.exp (I • K) = U) : K = cfc g U := by
  have hN : IsStarNormal (I • K) := ⟨by
    simp only [Commute, SemiconjBy, star_smul, hK.star_eq, smul_mul_smul_comm, mul_comm]⟩
  rw [← hKU, ← CFC.exp_eq_normedSpace_exp (𝕜 := ℂ), ← cfc_comp_smul ..,
    ← cfc_comp' (hg := ((Matrix.finite_spectrum K).image _).continuousOn g) ..]
  conv_lhs => rw [← cfc_id' ℂ K]
  refine cfc_congr fun y hy ↦ ?_
  rw [← hK.spectrumRestricts.algebraMap_image] at hy
  obtain ⟨r, hr, rfl⟩ := hy
  have := g_exp r (hKs hr)
  simpa [← exp_eq_exp_ℂ, smul_eq_mul] using this.symm

end OMA.P477061

open scoped Matrix.Norms.L2Operator in
open OMA.P477061 in
theorem OMA.solution : type_of% @OMA.S_mo_477061.main := by
  intro n
  refine ⟨fun H hH => exp_mem H hH.1, fun U hU => ⟨cfc g U, ⟨⟨isSA_cfc_g U, spec_cfc_g U hU⟩,
    exp_cfc_g U hU⟩, fun K hK => uniq U K hK.1.1 hK.1.2 hK.2⟩⟩
