import Mathlib

namespace OMA.S_mo_132209

open Set Filter
open scoped Topology Cardinal

def StarCountable (X : Type) [TopologicalSpace X] : Prop :=
  ∀ U : Set (Set X), (∀ V ∈ U, IsOpen V) → ⋃₀ U = univ →
    ∃ K : Set X, K.Countable ∧ ∀ x : X, ∃ V ∈ U, x ∈ V ∧ (K ∩ V).Nonempty

def SemiStratifiable (X : Type) [TopologicalSpace X] : Prop :=
  ∃ g : ℕ → X → Set X,
    (∀ n x, IsOpen (g n x) ∧ x ∈ g n x ∧ g (n+1) x ⊆ g n x) ∧
    ∀ x (s : ℕ → X), (∀ n, x ∈ g n (s n)) → Tendsto s atTop (𝓝 x)

theorem main : ∃ (X : Type) (_ : TopologicalSpace X),
    StarCountable X ∧ SemiStratifiable X ∧ 𝔠 < Cardinal.mk X := by
  sorry

end OMA.S_mo_132209
