import OMAStatements.S_mo_342361
import Mathlib

open Filter ContinuousLinearMap

namespace OMA.P_mo_342361

private noncomputable def coordinate {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (e : H) : H →L[ℂ] ℂ :=
  (inner ℂ e e)⁻¹ • innerSL ℂ e

private theorem coordinate_self {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {e : H} (he : e ≠ 0) : coordinate e e = 1 := by
  simpa [coordinate, innerSL_apply_apply] using inv_mul_cancel₀ (inner_self_ne_zero.mpr he :
    inner ℂ e e ≠ 0)

private noncomputable def algebra {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (φ : H →L[ℂ] ℂ) : Subalgebra ℂ (H →L[ℂ] H) where
  carrier := {T | ∃ (c : ℂ) (x : H), ∀ y, T y = c • y + φ y • x}
  zero_mem' := ⟨0, 0, by simp⟩
  one_mem' := ⟨1, 0, by simp⟩
  algebraMap_mem' c := ⟨c, 0, by simp [Algebra.algebraMap_eq_smul_one]⟩
  add_mem' := by
    rintro T S ⟨a, x, hT⟩ ⟨b, y, hS⟩
    refine ⟨a + b, x + y, fun z ↦ ?_⟩
    simp only [add_apply, hT, hS, add_smul, smul_add]
    abel
  mul_mem' := by
    rintro T S ⟨a, x, hT⟩ ⟨b, y, hS⟩
    refine ⟨a * b, a • y + b • x + φ y • x, fun z ↦ ?_⟩
    change T (S z) = _
    simp only [hT, hS, map_add, map_smul, smul_eq_mul, add_smul, smul_add,
      smul_smul]
    module

private theorem main : ∀ (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H], ¬ FiniteDimensional ℂ H →
    ∃ A : Subalgebra ℂ (H →L[ℂ] H), ¬ FiniteDimensional ℂ A ∧
      ∀ (u : ℕ → A) (T : H →L[ℂ] H),
        (∀ x : H, Tendsto (fun n ↦ (u n : H →L[ℂ] H) x) atTop (nhds (T x))) →
        Tendsto (fun n ↦ (u n : H →L[ℂ] H)) atTop (nhds T) := by
  classical
  intro H _ _ _ hinf
  let _ : Nontrivial H := not_subsingleton_iff_nontrivial.mp fun h ↦ hinf inferInstance
  obtain ⟨e, he⟩ := exists_ne (0 : H)
  have hspan : Submodule.span ℂ {e} ≠ ⊤ := by
    intro ht
    exact hinf (Module.finite_def.mpr ⟨{e}, by simpa using ht⟩)
  obtain ⟨v, hv⟩ := SetLike.exists_not_mem_of_ne_top _ hspan
  let φ := coordinate e
  have hφ : φ e = 1 := coordinate_self he
  let w := v - φ v • e
  have hφw : φ w = 0 := by simp [w, hφ]
  have hw : w ≠ 0 := by
    intro h0
    apply hv
    rw [sub_eq_zero.mp h0]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  let ψ := coordinate w
  have hψ : ψ w = 1 := coordinate_self hw
  let A := algebra φ
  refine ⟨A, ?_, ?_⟩
  · intro hfin
    let F := smulRightL ℂ H H φ
    let F' : H →ₗ[ℂ] A.toSubmodule := F.toLinearMap.codRestrict A.toSubmodule (fun x ↦ by
      change F x ∈ A
      exact ⟨0, x, by simp [F, smulRightL_apply_apply]⟩)
    have hF : Function.Injective F' := by
      intro x y hxy
      have heq := congrArg (fun t : A.toSubmodule ↦ (t : H →L[ℂ] H) e) hxy
      simpa [F', F, smulRightL_apply_apply, hφ] using heq
    let _ : FiniteDimensional ℂ A.toSubmodule := hfin
    exact hinf (FiniteDimensional.of_injective F' hF)
  · intro u T hu
    let α (S : H →L[ℂ] H) : ℂ := ψ (S w)
    let β (S : H →L[ℂ] H) : H := S e - α S • e
    let R (S : H →L[ℂ] H) : H →L[ℂ] H := α S • 1 + φ.smulRight (β S)
    have hR (S : H →L[ℂ] H) (hS : S ∈ A) : R S = S := by
      obtain ⟨c, x, hx⟩ := hS
      have ha : α S = c := by simp [α, hx w, hφw, hψ]
      have hb : β S = x := by simp [β, ha, hx e, hφ]
      ext y
      simpa [R, ha, hb] using (hx y).symm
    have ha : Tendsto (fun n ↦ α (u n)) atTop (nhds (α T)) :=
      (ψ.continuous.tendsto (T w)).comp (hu w)
    have hb : Tendsto (fun n ↦ β (u n)) atTop (nhds (β T)) :=
      (hu e).sub (ha.smul_const e)
    have hc : Tendsto (fun n ↦ R (u n)) atTop (nhds (R T)) := by
      have hF := ((smulRightL ℂ H H φ).continuous.tendsto (β T)).comp hb
      simpa only [R, Function.comp_apply, smulRightL_apply_apply] using
        (ha.smul_const (1 : H →L[ℂ] H)).add hF
    have hc' : Tendsto (fun n ↦ (u n : H →L[ℂ] H)) atTop (nhds (R T)) := by
      simpa only [hR _ (u _).property] using hc
    have heq : R T = T := by
      ext x
      exact tendsto_nhds_unique (((apply ℂ H x).continuous.tendsto (R T)).comp hc') (hu x)
    rwa [heq] at hc'

end OMA.P_mo_342361

theorem OMA.solution : type_of% @OMA.S_mo_342361.main := OMA.P_mo_342361.main
