import OMAStatements.S_mo_97530
import Mathlib

namespace H97530
open OMA.S_mo_97530

lemma relG2 : t⁻¹ * y * t = y ^ 2 := by
  have h : PresentedGroup.mk relsG (ft⁻¹ * fy * ft * (fy ^ 2)⁻¹) = 1 :=
    PresentedGroup.one_of_mem (by simp [relsG])
  simp only [map_mul, map_inv, map_pow] at h
  have h' : t⁻¹ * y * t * (y ^ 2)⁻¹ = 1 := h
  exact mul_inv_eq_one.mp h'

/-- The natural map from `⟨y, t | t⁻¹ y t = y²⟩` to `G`. -/
def φ : BS →* G := PresentedGroup.toGroup (f := ![y, t]) (by
  intro r hr
  simp only [relsBS, Set.mem_singleton_iff] at hr
  subst hr
  simp only [bt, by', map_mul, map_inv, map_pow, FreeGroup.lift_apply_of,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [relG2]; group)

/-- The retraction of `G` onto `⟨y, t | t⁻¹ y t = y²⟩` killing `x`. -/
def ψ : G →* BS := PresentedGroup.toGroup (f := ![1, PresentedGroup.of 0, PresentedGroup.of 1]) (by
  have hb : (PresentedGroup.of 1 : BS)⁻¹ * PresentedGroup.of 0 * PresentedGroup.of 1
      = (PresentedGroup.of 0) ^ 2 := by
    have h : PresentedGroup.mk relsBS (bt⁻¹ * by' * bt * (by' ^ 2)⁻¹) = 1 :=
      PresentedGroup.one_of_mem (by simp [relsBS])
    simp only [map_mul, map_inv, map_pow] at h
    exact mul_inv_eq_one.mp h
  intro r hr
  simp only [relsG, Set.mem_insert_iff, Set.mem_singleton_iff] at hr
  rcases hr with rfl | rfl | rfl
  · simp [fx, fy]
  · simp only [ft, fy, map_mul, map_inv, map_pow, FreeGroup.lift_apply_of]
    simp only [Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_zero, Matrix.head_cons,
      Matrix.tail_cons]
    rw [hb]; group
  · simp [fx, fy, ft])

lemma ψφ : ψ.comp φ = MonoidHom.id BS := by
  apply PresentedGroup.ext
  intro i
  fin_cases i <;> simp [φ, ψ, y, t, PresentedGroup.toGroup.of]

lemma φinj : Function.Injective φ := by
  intro a b h
  have h2 : (ψ.comp φ) a = (ψ.comp φ) b := congrArg ψ h
  rwa [ψφ] at h2

end H97530

open OMA.S_mo_97530 H97530 in
theorem OMA.solution : type_of% @OMA.S_mo_97530.main := by
  have hr : φ.range = Subgroup.closure ({y, t} : Set G) := by
    rw [MonoidHom.range_eq_map, ← PresentedGroup.closure_range_of, MonoidHom.map_closure]
    congr 1
    ext g
    simp only [Set.mem_image, Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      fin_cases i <;> simp [φ, PresentedGroup.toGroup.of]
    · rintro (rfl | rfl)
      · exact ⟨_, ⟨0, rfl⟩, by simp [φ, PresentedGroup.toGroup.of]⟩
      · exact ⟨_, ⟨1, rfl⟩, by simp [φ, PresentedGroup.toGroup.of]⟩
  refine ⟨(MonoidHom.ofInjective φinj).trans (MulEquiv.subgroupCongr hr), ?_, ?_⟩
  · show φ (PresentedGroup.of 0) = y
    simp [φ]
  · show φ (PresentedGroup.of 1) = t
    simp [φ]
