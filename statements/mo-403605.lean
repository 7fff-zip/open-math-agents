import Mathlib

namespace OMA.S_mo_403605

/-- `A ⊆ Y` is `F_σδ`: a countable intersection of countable unions of closed sets. -/
def IsFSigmaDelta {Y : Type} [TopologicalSpace Y] (A : Set Y) : Prop :=
  ∃ F : ℕ → ℕ → Set Y, (∀ n m, IsClosed (F n m)) ∧ A = ⋂ n, ⋃ m, F n m

/-- `Z` is a `K_σδ` space: homeomorphic to an `F_σδ` subset of a compact space `Y`. -/
def IsKSigmaDelta (Z : Type) [TopologicalSpace Z] : Prop :=
  ∃ (Y : Type) (_ : TopologicalSpace Y), CompactSpace Y ∧
    ∃ A : Set Y, IsFSigmaDelta A ∧ Nonempty (Z ≃ₜ A)

/-- `X` is `𝒦`-analytic: some `K_σδ` space continuously surjects onto it. -/
def IsKAnalytic (X : Type) [TopologicalSpace X] : Prop :=
  ∃ (Z : Type) (_ : TopologicalSpace Z), IsKSigmaDelta Z ∧
    ∃ f : Z → X, Continuous f ∧ Function.Surjective f

/-- MathOverflow 403605, "Are open subsets of a σ-compact LCH space 𝒦-analytic?"
https://mathoverflow.net/questions/403605

The asker asks whether the claim of Guedj–Zeriahi (Cor. 4.13), with the extra hypothesis of
σ-compactness, holds: every open subset `A` of a locally compact Hausdorff σ-compact space `X`
is `𝒦`-analytic (with the definitions above, copied from the question; `A` carries the subspace
topology). -/
theorem main : ∀ (X : Type) [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    [SigmaCompactSpace X] (A : Set X), IsOpen A → IsKAnalytic A := by
  sorry

end OMA.S_mo_403605
