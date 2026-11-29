import OMAStatements.S_mo_500783
import Mathlib

namespace OMA.P500783

theorem key {𝕜 : Type*} {X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (Y : Submodule 𝕜 X) (l : X →L[𝕜] 𝕜) :
    sSup ((fun y => ‖l y‖) '' {y : X | y ∈ Y ∧ ‖y‖ = 1}) =
      sInf ((fun m : X →L[𝕜] 𝕜 => ‖l - m‖) '' {m | ∀ y ∈ Y, m y = 0}) := by
  set f : Y →L[𝕜] 𝕜 := l.comp Y.subtypeL with hf
  set s := (fun y => ‖l y‖) '' {y : X | y ∈ Y ∧ ‖y‖ = 1} with hs
  have hs0 : ∀ a ∈ s, 0 ≤ a := by
    rintro a ⟨y, -, rfl⟩; exact norm_nonneg _
  have hsle : ∀ a ∈ s, a ≤ ‖f‖ := by
    rintro a ⟨y, ⟨hyY, hy1⟩, rfl⟩
    have := f.le_opNorm ⟨y, hyY⟩
    simp only [hf, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply] at this
    simpa [Submodule.coe_norm, hy1] using this
  have hS0 : 0 ≤ sSup s := Real.sSup_nonneg hs0
  have hLHS : sSup s = ‖f‖ := by
    apply le_antisymm (Real.sSup_le hsle (norm_nonneg _))
    refine f.opNorm_le_bound hS0 fun y => ?_
    by_cases hy : y = 0
    · simp [hy]
    have hyn : (‖(y : X)‖ : ℝ) ≠ 0 := by
      rw [norm_ne_zero_iff]; exact_mod_cast hy
    set u : X := ((‖(y : X)‖⁻¹ : ℝ) : 𝕜) • (y : X) with hu
    have huY : u ∈ Y := Y.smul_mem _ y.2
    have hu1 : ‖u‖ = 1 := by
      rw [hu, norm_smul, RCLike.norm_ofReal, abs_inv, abs_norm, inv_mul_cancel₀ hyn]
    have hmem : ‖l u‖ ∈ s := ⟨u, ⟨huY, hu1⟩, rfl⟩
    have hbdd : BddAbove s := ⟨‖f‖, hsle⟩
    have h1 := le_csSup hbdd hmem
    have hlu : ‖l u‖ = ‖(y : X)‖⁻¹ * ‖l y‖ := by
      rw [hu, map_smul, norm_smul, RCLike.norm_ofReal, abs_inv, abs_norm]
    have hfy : f y = l y := rfl
    rw [hfy, Submodule.coe_norm]
    rw [hlu] at h1
    have hpos : 0 < ‖(y : X)‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hyn)
    rw [inv_mul_le_iff₀ hpos] at h1
    linarith [mul_comm (sSup s) ‖(y : X)‖]
  obtain ⟨g, hg, hgn⟩ := exists_extension_norm_eq Y f
  have hmem : l - g ∈ {m : X →L[𝕜] 𝕜 | ∀ y ∈ Y, m y = 0} := by
    intro y hy
    have := hg ⟨y, hy⟩
    simp only [hf, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply] at this
    simp [this]
  have hlow : ∀ m ∈ {m : X →L[𝕜] 𝕜 | ∀ y ∈ Y, m y = 0}, ‖f‖ ≤ ‖l - m‖ := by
    intro m hm
    refine f.opNorm_le_bound (norm_nonneg _) fun y => ?_
    have h2 : f y = (l - m) y := by
      simp [hf, hm y y.2]
    rw [h2, Submodule.coe_norm]
    exact (l - m).le_opNorm y
  have hRHS : IsLeast ((fun m : X →L[𝕜] 𝕜 => ‖l - m‖) '' {m | ∀ y ∈ Y, m y = 0}) ‖f‖ := by
    refine ⟨⟨l - g, hmem, ?_⟩, ?_⟩
    · simp [hgn]
    · rintro a ⟨m, hm, rfl⟩; exact hlow m hm
  rw [hLHS, hRHS.csInf_eq]

end OMA.P500783

theorem OMA.solution : type_of% @OMA.S_mo_500783.main := by
  intro 𝕜 X _ _ _ _ Y _ l
  exact OMA.P500783.key Y l
