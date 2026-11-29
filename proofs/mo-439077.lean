import OMAStatements.S_mo_439077
import Mathlib

namespace OMA.MO439077

open OMA.S_mo_439077

private theorem ratFuncRepresentationSubsingleton (V : Type) [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] [Module (RatFunc ℂ) V] [IsScalarTower ℂ (RatFunc ℂ) V] :
    Subsingleton V := by
  have hzero (v : V) : v = 0 := by
    by_contra hv
    let L : RatFunc ℂ →ₗ[ℂ] V :=
      { toFun := fun a => a • v
        map_add' := fun a b => add_smul a b v
        map_smul' := fun c a => smul_assoc c a v }
    let : FiniteDimensional ℂ (RatFunc ℂ) :=
      FiniteDimensional.of_injective L (smul_left_injective (RatFunc ℂ) hv)
    exact RatFunc.transcendental_X
      (isIntegral_of_noetherian (inferInstance : IsNoetherian ℂ (RatFunc ℂ)) RatFunc.X).isAlgebraic
  exact ⟨fun x y => (hzero x).trans (hzero y).symm⟩

private theorem main : (∀ (R S : Type) [Ring R] [Ring S] [Algebra ℂ R] [Algebra ℂ S]
    [FiniteDimensional ℂ S] (f : R →ₐ[ℂ] S),
    (∀ W : Submodule ℂ S,
      (∀ r w, w ∈ W → f r * w ∈ W) → ∀ s w, w ∈ W → s * w ∈ W) →
    Function.Surjective f) ∧
  (¬ Function.Surjective diagonal) ∧
  (∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [Module (RatFunc ℂ) V] [IsScalarTower ℂ (RatFunc ℂ) V], Subsingleton V) ∧
  (∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [Module (RatFunc ℂ × RatFunc ℂ) V] [IsScalarTower ℂ (RatFunc ℂ × RatFunc ℂ) V],
    Subsingleton V) := by
  refine ⟨?_, ?_, ratFuncRepresentationSubsingleton, ?_⟩
  · intro R S _ _ _ _ _ f hclosed
    let W := f.toLinearMap.range
    have hR (r : R) (w : S) (hw : w ∈ W) : f r * w ∈ W := by
      obtain ⟨t, rfl⟩ := hw
      exact ⟨r * t, f.map_mul r t⟩
    have h1 : (1 : S) ∈ W := ⟨1, f.map_one⟩
    intro s
    have hs : s ∈ W := by simpa using hclosed W hR s 1 h1
    exact hs
  · intro hsurj
    obtain ⟨a, ha⟩ := hsurj (0, 1)
    have hzero : a = 0 := congrArg Prod.fst ha
    have hone : a = 1 := congrArg Prod.snd ha
    exact zero_ne_one (hzero.symm.trans hone)
  · intro V _ _ _ _ _
    let : Module (RatFunc ℂ) V := Module.compHom V diagonal.toRingHom
    let : IsScalarTower ℂ (RatFunc ℂ) V :=
      IsScalarTower.of_algebraMap_smul fun c v => by
        change diagonal (algebraMap ℂ (RatFunc ℂ) c) • v = c • v
        rw [AlgHom.commutes, algebraMap_smul]
    exact ratFuncRepresentationSubsingleton V

end OMA.MO439077

theorem OMA.solution : type_of% @OMA.S_mo_439077.main := OMA.MO439077.main
