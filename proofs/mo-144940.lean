import OMAStatements.S_mo_144940
import Mathlib

namespace OMA.P_mo_144940
open OMA.S_mo_144940
open scoped TensorProduct

lemma negOne_mem (N : ℕ) (hN : Even N) :
    (-1 : Matrix (Fin N) (Fin N) ℝ) ∈ Matrix.specialOrthogonalGroup (Fin N) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
  refine ⟨by simp, ?_⟩
  rw [Matrix.det_neg]
  simp [hN.neg_one_pow]

end OMA.P_mo_144940

theorem OMA.solution : type_of% @OMA.S_mo_144940.main := by
  intro N _ hN V _ _ ρ hρ f hf
  set g0 : Matrix.specialOrthogonalGroup (Fin N) ℝ := ⟨-1, OMA.P_mo_144940.negOne_mem N hN⟩
  have hcent : ∀ g, g0 * g = g * g0 := by
    intro g; ext1; simp [g0]
  have hsq : g0 * g0 = 1 := by ext1; simp [g0]
  set T := ρ g0
  have hT2 : ∀ v, T (T v) = v := by
    intro v
    have := congrArg (fun φ => φ v) (congrArg ρ hsq)
    simpa [T, map_mul] using this
  have hTc : ∀ g v, T (ρ g v) = ρ g (T v) := by
    intro g v
    have := congrArg (fun φ => φ v) (congrArg ρ (hcent g))
    simpa [T, map_mul] using this
  -- the +1 eigenspace of T
  let W : Submodule ℂ V := LinearMap.ker (T - 1)
  have hW : ∀ g, ∀ v ∈ W, ρ g v ∈ W := by
    intro g v hv
    simp only [W, LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero] at hv ⊢
    rw [hTc, hv]
  have hTT : TensorProduct.map T T = LinearMap.id := by
    rcases hρ.2 W hW with h | h
    · have hneg : T = -LinearMap.id := by
        ext v
        have hmem : T v + v ∈ W := by
          simp only [W, LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, map_add,
            hT2]
          abel
        rw [h, Submodule.mem_bot] at hmem
        simp only [LinearMap.neg_apply, LinearMap.id_apply]
        exact eq_neg_of_add_eq_zero_left hmem
      rw [hneg]
      apply TensorProduct.ext'
      intro x y
      simp [TensorProduct.neg_tmul, TensorProduct.tmul_neg]
    · have hid : T = LinearMap.id := by
        ext v
        have hmem : v ∈ W := by rw [h]; trivial
        simpa [W, sub_eq_zero] using hmem
      rw [hid]
      exact TensorProduct.map_id
  refine LinearMap.ext fun v => ?_
  have h1 := hf g0 v
  have hfund : OMA.S_mo_144940.fundamental N g0 v = -v := by
    have hm : ((-1 : Matrix (Fin N) (Fin N) ℝ).map (algebraMap ℝ ℂ)) = -1 := by
      ext a b
      by_cases hab : a = b <;> simp [hab]
    simp only [OMA.S_mo_144940.fundamental, g0]
    rw [hm, Matrix.neg_mulVec, Matrix.one_mulVec]
  rw [hfund, hTT, map_neg, LinearMap.id_apply] at h1
  have h2 : (2 : ℂ) • f v = 0 := by
    rw [two_smul]
    nth_rewrite 1 [← neg_neg (f v)]
    rw [h1]; simp
  simpa using (smul_eq_zero.mp h2).resolve_left two_ne_zero
