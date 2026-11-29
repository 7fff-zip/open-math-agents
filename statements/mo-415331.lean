import Mathlib

namespace OMA.S_mo_415331

-- Source https://mathoverflow.net/questions/415331.
-- The splitting assertion holds for every finite-dimensional X and every M.
theorem main : ∀ (k A X M : Type) [Field k] [Ring A] [Algebra k A] [Module.Finite k A]
    [AddCommGroup X] [Module k X] [Module A X] [IsScalarTower k A X] [Module.Finite k X]
    [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M]
    (f : M →ₗ[A] X), Function.Surjective f →
    (∀ (N : Type) [AddCommGroup N] [Module k N] [Module A N] [IsScalarTower k A N]
      [Module.Finite k N] (q : M →ₗ[A] N) (g : N →ₗ[A] X),
      Function.Surjective q → Function.Surjective g → g.comp q = f →
      ∃ s : X →ₗ[A] N, g.comp s = LinearMap.id) →
    ∃ s : X →ₗ[A] M, f.comp s = LinearMap.id := by sorry

end OMA.S_mo_415331
