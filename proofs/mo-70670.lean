import OMAStatements.S_mo_70670
import Mathlib

namespace OMA.P_mo_70670
open TensorProduct OMA.S_mo_70670

abbrev G := ℤˣ × ℤˣ
abbrev H := MonoidAlgebra ℚ G
abbrev V := Fin 2 → ℚ

noncomputable def coact (x : G) : V →ₗ[ℚ] V ⊗[ℚ] H :=
  (TensorProduct.mk ℚ V H).flip (MonoidAlgebra.single x 1)

noncomputable def actχ (χ : G →* ℚ) : V ⊗[ℚ] H →ₗ[ℚ] V :=
  (TensorProduct.rid ℚ V).toLinearMap ∘ₗ (MonoidAlgebra.lift ℚ ℚ G χ).toLinearMap.lTensor V

lemma coact_apply (x : G) (m : V) : coact x m = m ⊗ₜ MonoidAlgebra.single x 1 := rfl

lemma actχ_tmul (χ : G →* ℚ) (m : V) (h : H) :
    actχ χ (m ⊗ₜ h) = MonoidAlgebra.lift ℚ ℚ G χ h • m := by
  simp [actχ]

lemma coact_isRightCoaction (x : G) : IsRightCoaction ℚ H V (coact x) := by
  constructor
  · apply LinearMap.ext
    intro m
    simp [coact_apply]
  · apply LinearMap.ext
    intro m
    simp [coact_apply]

lemma actχ_isRightAction (χ : G →* ℚ) : IsRightAction ℚ H V (actχ χ) := by
  constructor
  · intro m h h'
    simp only [actχ_tmul, map_mul, smul_smul, mul_comm]
  · intro m
    simp [actχ_tmul]

lemma isYD (x : G) (χ : G →* ℚ) : IsYD ℚ H V (coact x) (actχ χ) := by
  refine ⟨coact_isRightCoaction x, actχ_isRightAction χ, ?_⟩
  apply TensorProduct.ext'
  intro m h
  induction h using MonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [tmul_add, map_add, hf, hg]
  | single g c =>
    simp [ydLeft, ydRight, coact_apply, actχ_tmul, MonoidAlgebra.comul_single, mul_comm]
    rw [show MonoidAlgebra.single (x * g) c = c • MonoidAlgebra.single (x * g) (1 : ℚ) by
      rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one], tmul_smul, ← smul_tmul', smul_smul]

lemma braiding_tmul (x : G) (χ : G →* ℚ) (m n : V) :
    braiding ℚ H V (coact x) (actχ χ) (m ⊗ₜ n) = n ⊗ₜ (χ x • m) := by
  simp [braiding, coact_apply, actχ_tmul]

noncomputable def toQ : ℤˣ →* ℚ := (Units.coeHom ℚ).comp (Units.map (Int.castRingHom ℚ).toMonoidHom)

noncomputable def χ1 : G →* ℚ := toQ.comp (MonoidHom.fst ℤˣ ℤˣ)
noncomputable def χ2 : G →* ℚ := toQ.comp (MonoidHom.fst ℤˣ ℤˣ * MonoidHom.snd ℤˣ ℤˣ)
noncomputable def χ3 : G →* ℚ := toQ.comp (MonoidHom.snd ℤˣ ℤˣ)

lemma braiding_eq (x y : G) (χ ψ : G →* ℚ) (hxy : χ x = ψ y) :
    braiding ℚ H V (coact x) (actχ χ) = braiding ℚ H V (coact y) (actχ ψ) := by
  apply TensorProduct.ext'
  intro m n
  rw [braiding_tmul, braiding_tmul, hxy]

lemma actχ_single (χ : G →* ℚ) (x : G) (m : V) :
    actχ χ (m ⊗ₜ MonoidAlgebra.single x 1) = χ x • m := by
  simp [actχ_tmul]

lemma ne_of_val (c d : ℚ) (h : c • (fun _ => 1 : V) = d • (fun _ => 1 : V)) : c = d := by
  have := congrFun h 0
  simpa using this

end OMA.P_mo_70670

open OMA.P_mo_70670 in
theorem OMA.solution : type_of% @OMA.S_mo_70670.main := by
  refine ⟨⟨ℚ, H, V, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, coact ((-1 : ℤˣ), (1 : ℤˣ)), actχ χ1, actχ χ2, isYD _ _, isYD _ _, ?_, ?_⟩,
    ⟨ℚ, H, V, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, coact ((-1 : ℤˣ), (1 : ℤˣ)), coact ((-1 : ℤˣ), (-1 : ℤˣ)), actχ χ1,
    isYD _ _, isYD _ _, ?_, ?_⟩⟩
  · intro h
    have h1 := LinearMap.congr_fun h ((fun _ => 1 : V) ⊗ₜ MonoidAlgebra.single ((1 : ℤˣ), (-1 : ℤˣ)) 1)
    rw [actχ_single, actχ_single] at h1
    have h2 := ne_of_val _ _ h1
    simp [χ1, χ2, toQ] at h2
    norm_num at h2
  · apply braiding_eq
    simp [χ1, χ2, toQ]
  · intro h
    have h1 := congrArg (actχ χ3) (LinearMap.congr_fun h (fun _ => 1 : V))
    rw [coact_apply, coact_apply, actχ_single, actχ_single] at h1
    have h2 := ne_of_val _ _ h1
    simp [χ3, toQ] at h2
    norm_num at h2
  · apply braiding_eq
    simp [χ1, toQ]
