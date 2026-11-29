import OMAStatements.S_mo_29939

open OMA.S_mo_29939 TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_29939.main := by
  intro A B M _ _ _ _ _ _ _ p _ q _ _ hflat
  let : Module.Flat A M := hflat
  let N := LocalizedModule q.primeCompl M
  let g : M →ₗ[B] N := LocalizedModule.mkLinearMap q.primeCompl M
  have hN : Module.Flat A N := by
    refine Module.Flat.iff_lTensor_injectiveₛ.mpr fun P _ _ U => ?_
    rw [← AlgebraTensorModule.coe_lTensor (A := B)]
    rw [← IsLocalizedModule.map_lTensor (R := A) B q.primeCompl U.subtype g]
    apply IsLocalizedModule.map_injective
    rw [AlgebraTensorModule.coe_lTensor]
    exact Module.Flat.lTensor_preserves_injective_linearMap U.subtype Subtype.val_injective
  let : Algebra (Localization.AtPrime p) (Localization.AtPrime q) :=
    Localization.AtPrime.algebraOfLiesOver p q
  let : Module (Localization.AtPrime p) N := localizedScalars (M := M) p q
  have hcompat : IsScalarTower A (Localization.AtPrime p) N :=
    IsScalarTower.of_algebraMap_smul fun r x => by
      change algebraMap (Localization.AtPrime p) (Localization.AtPrime q)
        (algebraMap A (Localization.AtPrime p) r) • x = r • x
      rw [← IsScalarTower.algebraMap_apply A (Localization.AtPrime p) (Localization.AtPrime q)]
      exact IsScalarTower.algebraMap_smul (Localization.AtPrime q) r x
  exact (Module.flat_iff_of_isLocalization (Localization.AtPrime p) p.primeCompl N).mpr hN
