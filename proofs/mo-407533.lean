import OMAStatements.S_mo_407533
import Mathlib

namespace OMA.P407533

open Matrix
open scoped Kronecker

abbrev I2 := Fin 2
abbrev J := Fin 2 × Fin 2
abbrev M := Matrix J J ℂ
abbrev M2 := Matrix I2 I2 ℂ

noncomputable def K : TensorProduct ℂ M2 M2 ≃ₐ[ℂ] M := kroneckerAlgEquiv I2 I2 ℂ

noncomputable def fA : M2 →ₐ[ℂ] M := K.toAlgHom.comp Algebra.TensorProduct.includeLeft
noncomputable def fB0 : M2 →ₐ[ℂ] M := K.toAlgHom.comp Algebra.TensorProduct.includeRight

theorem fA_apply (a : M2) : fA a = a ⊗ₖ (1 : M2) := by
  simp [fA, K]
theorem fB0_apply (b : M2) : fB0 b = (1 : M2) ⊗ₖ b := by
  simp [fB0, K]

def U : M := 1 + single (0, 0) (0, 1) 1
def U' : M := 1 - single (0, 0) (0, 1) 1

theorem UU' : U * U' = 1 := by
  simp [U, U', add_mul, mul_sub]
theorem U'U : U' * U = 1 := by
  simp [U, U', sub_mul, mul_add]

noncomputable def fB : M2 →ₐ[ℂ] M where
  toFun b := U * fB0 b * U'
  map_one' := by simp [UU']
  map_mul' a b := by
    simp only [map_mul]
    calc U * (fB0 a * fB0 b) * U' = U * fB0 a * (U' * U) * fB0 b * U' := by
          rw [U'U]; simp [mul_assoc]
      _ = _ := by simp [mul_assoc]
  map_zero' := by simp
  map_add' a b := by simp [mul_add, add_mul]
  commutes' c := by
    simp [Algebra.algebraMap_eq_smul_one, UU']

theorem fB_apply (b : M2) : fB b = U * ((1 : M2) ⊗ₖ b) * U' := by
  simp [fB, fB0_apply]


theorem left_U (i : I2) : fA (single i 1 1) * U = fA (single i 1 1) := by
  rw [fA_apply, U, mul_add, mul_one, add_eq_left]
  ext ⟨p, k⟩ ⟨q, l⟩
  simp [Matrix.mul_apply, single, Fintype.sum_prod_type, Fin.sum_univ_two]

theorem U'_right (j : I2) : U' * fA (single 1 j 1) = fA (single 1 j 1) := by
  rw [fA_apply, U', sub_mul, one_mul, sub_eq_self]
  ext ⟨p, k⟩ ⟨q, l⟩
  simp [Matrix.mul_apply, single, Fintype.sum_prod_type, Fin.sum_univ_two]

theorem term (i j : I2) (m : M2) :
    fA (single i 1 1) * fB m * fA (single 1 j 1) = single i j 1 ⊗ₖ m := by
  have h1 := left_U i
  have h2 := U'_right j
  rw [fB_apply, show fA (single i 1 1) * (U * (1 ⊗ₖ m) * U') * fA (single 1 j 1)
      = (fA (single i 1 1) * U) * (1 ⊗ₖ m) * (U' * fA (single 1 j 1)) by simp [mul_assoc],
    h1, h2, fA_apply, fA_apply, ← mul_kronecker_mul, ← mul_kronecker_mul]
  simp

theorem decomp (X : M) : X = ∑ i : I2, ∑ j : I2,
    fA (single i 1 1) * fB (Matrix.of fun k l => X (i, k) (j, l)) * fA (single 1 j 1) := by
  simp only [term]
  ext ⟨p, k⟩ ⟨q, l⟩
  simp only [Matrix.sum_apply, Fin.sum_univ_two]
  fin_cases p <;> fin_cases q <;> simp [single]

theorem fA_inj : Function.Injective fA := by
  intro a b h
  ext i j
  have := congrFun (congrFun h (i, 0)) (j, 0)
  simpa [fA_apply, kronecker_apply] using this

theorem fB_inj : Function.Injective fB := by
  intro a b h
  have h' : U' * fB a * U = U' * fB b * U := by rw [h]
  have e : ∀ c, U' * fB c * U = 1 ⊗ₖ c := by
    intro c
    rw [fB_apply]
    calc U' * (U * (1 ⊗ₖ c) * U') * U = (U' * U) * (1 ⊗ₖ c) * (U' * U) := by simp [mul_assoc]
      _ = _ := by simp [U'U]
  rw [e, e] at h'
  ext i j
  have := congrFun (congrFun h' (0, i)) (0, j)
  simpa [kronecker_apply] using this

theorem noncomm : fA (single 0 1 1) * fB (single 0 0 1) ≠ fB (single 0 0 1) * fA (single 0 1 1) := by
  intro h
  have := congrFun (congrFun h (0, 0)) (1, 1)
  rw [fA_apply, fB_apply] at this
  simp [U, U', Matrix.mul_apply, kronecker_apply, single, Fintype.sum_prod_type, Fin.sum_univ_two,
    add_mul, sub_mul, mul_sub] at this


abbrev V := J → ℂ

noncomputable def φ : M ≃ₐ[ℂ] Module.End ℂ V := Matrix.toLinAlgEquiv'

noncomputable def gA : M2 →ₐ[ℂ] Module.End ℂ V := φ.toAlgHom.comp fA
noncomputable def gB : M2 →ₐ[ℂ] Module.End ℂ V := φ.toAlgHom.comp fB

theorem sup_top : gA.range ⊔ gB.range = ⊤ := by
  rw [eq_top_iff]
  intro x _
  have hx : x = φ (φ.symm x) := by simp
  rw [hx, decomp (φ.symm x)]
  simp only [map_sum, map_mul]
  refine Subalgebra.sum_mem _ fun i _ => Subalgebra.sum_mem _ fun j _ => ?_
  refine Subalgebra.mul_mem _ (Subalgebra.mul_mem _ ?_ ?_) ?_
  · exact Algebra.mem_sup_left ⟨_, rfl⟩
  · exact Algebra.mem_sup_right ⟨_, rfl⟩
  · exact Algebra.mem_sup_left ⟨_, rfl⟩

theorem gA_inj : Function.Injective gA := φ.injective.comp fA_inj
theorem gB_inj : Function.Injective gB := φ.injective.comp fB_inj

noncomputable def iso : TensorProduct ℂ gA.range gB.range ≃ₐ[ℂ] ↥(gA.range ⊔ gB.range) :=
  (Algebra.TensorProduct.congr (AlgEquiv.ofInjective gA gA_inj).symm
    (AlgEquiv.ofInjective gB gB_inj).symm).trans
    (K.trans (φ.trans (Subalgebra.topEquiv.symm.trans (Subalgebra.equivOfEq _ _ sup_top.symm))))

end OMA.P407533

/-- The counterexample: V = C^4 = C^2 ⊗ C^2, A = M_2 ⊗ I, B = U (I ⊗ M_2) U^(-1), U = I + E_12. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_407533.main) := by
  intro h
  have h1 := (h OMA.P407533.V OMA.P407533.gA.range OMA.P407533.gB.range ⟨OMA.P407533.iso⟩).1
    _ ⟨Matrix.single 0 1 1, rfl⟩ _ ⟨Matrix.single 0 0 1, rfl⟩
  apply OMA.P407533.noncomm
  apply OMA.P407533.φ.injective
  simpa [OMA.P407533.gA, OMA.P407533.gB] using h1
