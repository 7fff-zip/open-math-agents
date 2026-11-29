import OMAStatements.S_mo_251580
import Mathlib

namespace OMA.P_mo_251580

open OMA.S_mo_251580

theorem mapDomain_eq_domCongr (R : Type*) [CommRing R] {W₁ W₂ : Type*} [Group W₁] [Group W₂]
    (φ : W₁ ≃* W₂) (x : MonoidAlgebra R W₁) :
    MonoidAlgebra.mapDomainLinearMap R R φ x = MonoidAlgebra.domCongr R R φ x := by
  ext g
  rw [MonoidAlgebra.coeff_mapDomainLinearMap, MonoidAlgebra.coeff_domCongr]
  have h : g = φ (φ.symm g) := (φ.apply_symm_apply g).symm
  conv_lhs => rw [h]
  exact Finsupp.mapDomain_apply φ.injective _ _

theorem transport (R : Type*) [CommRing R] {A B : Type*} [Ring A] [Ring B] [Algebra R A]
    [Algebra R B] (e : A ≃ₐ[R] B) {n : ℕ} (c : Fin n → A) (h : IsCellBasis R c) :
    IsCellBasis R (fun i => e (c i)) := by
  obtain ⟨Λ, _, _, M, _, C, star, hli, hsp, hmul, hinv, hsw, hC3⟩ := h
  refine ⟨Λ, inferInstance, inferInstance, M, inferInstance, C,
    e.toLinearMap ∘ₗ star ∘ₗ e.symm.toLinearMap, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hli.map' e.toLinearEquiv.toLinearMap e.toLinearEquiv.ker
  · have : Set.range (fun i => e (c i)) = e.toLinearMap '' Set.range c := by
      rw [← Set.range_comp]; rfl
    rw [this, ← Submodule.map_span, hsp, Submodule.map_top]
    exact LinearMap.range_eq_top.mpr e.surjective
  · intro x y
    simp [hmul]
  · intro x
    simp [hinv]
  · intro l S T
    simp [hsw]
  · intro a l S
    obtain ⟨r, hr⟩ := hC3 (e.symm a) l S
    refine ⟨r, fun T => ?_⟩
    have hm := Submodule.mem_map_of_mem (f := e.toLinearMap) (hr T)
    rw [Submodule.map_span] at hm
    have key : e.toLinearMap (e.symm a * c (C ⟨l, S, T⟩) - ∑ S', r S' • c (C ⟨l, S', T⟩)) =
        a * e (c (C ⟨l, S, T⟩)) - ∑ S', r S' • e (c (C ⟨l, S', T⟩)) := by
      simp [map_sum]
    rw [key] at hm
    refine Submodule.span_mono ?_ hm
    rintro _ ⟨x, ⟨μ, U, V, hμ, rfl⟩, rfl⟩
    exact ⟨μ, U, V, hμ, rfl⟩

end OMA.P_mo_251580

theorem OMA.solution : type_of% @OMA.S_mo_251580.main := by
  intro R _ _ _ W₁ W₂ _ _ φ n c h
  have hfun : (fun i => MonoidAlgebra.mapDomainLinearMap R R φ (c i)) =
      fun i => MonoidAlgebra.domCongr R R φ (c i) := by
    funext i
    exact OMA.P_mo_251580.mapDomain_eq_domCongr R φ (c i)
  rw [hfun]
  exact OMA.P_mo_251580.transport R _ c h
