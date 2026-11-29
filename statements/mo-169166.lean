import Mathlib

/-!
Source: https://mathoverflow.net/questions/169166

The asker clarifies that the indecomposable modules are finite-dimensional.
-/

open Function

namespace OMA.S_mo_169166

/-- Any direct sum decomposition has a zero summand. -/
def Indecomposable (A X : Type*) [Ring A] [AddCommGroup X] [Module A X] : Prop :=
  ∀ P Q : Submodule A X, IsCompl P Q → P = ⊥ ∨ Q = ⊥

theorem main :
    ∀ (K A X Y Z : Type*) [Field K] [Ring A] [Algebra K A] [FiniteDimensional K A]
      [AddCommGroup X] [Module A X] [Module K X] [IsScalarTower K A X]
      [AddCommGroup Y] [Module A Y] [Module K Y] [IsScalarTower K A Y]
      [AddCommGroup Z] [Module A Z]
      [FiniteDimensional K X] [FiniteDimensional K Y],
      Indecomposable A X → Indecomposable A Y →
      ∀ (f : X →ₗ[A] Y) (u : X →ₗ[A] Z) (v : Z →ₗ[A] Y),
        f ≠ 0 → ¬ Injective f → ¬ Surjective f →
        let i := f.rangeRestrict.prod u
        let q := f.range.subtype.coprod v
        Injective i → Exact i q → Surjective q →
        ¬ ∃ s : Y →ₗ[A] f.range × Z, q.comp s = LinearMap.id := by sorry

end OMA.S_mo_169166
