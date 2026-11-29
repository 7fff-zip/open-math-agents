import Mathlib

namespace OMA.S_mo_368291

open Filter Set Topology
open scoped Uniformity

def ClopenClasses {X : Type*} [TopologicalSpace X] (r : Setoid X) : Prop :=
  ∀ x, IsClopen {y | r.r x y}

def relation {X : Type*} (r : Setoid X) : Set (X × X) :=
  {p | r.r p.1 p.2}

def PartitionPrime {X : Type*} [TopologicalSpace X] (l : Ultrafilter X) : Prop :=
  ∀ r : Setoid X, ClopenClasses r → ∃ x, {y | r.r x y} ∈ l

theorem main :
    ∀ (X : Type*) [t : TopologicalSpace X] [T2Space X],
      TopologicalSpace.IsTopologicalBasis {s : Set X | IsClopen s} →
      ∃ u : UniformSpace X, u.toTopologicalSpace = t ∧
        (𝓤[u]).HasBasis (ClopenClasses (X := X)) relation ∧
        (@CompleteSpace X u ↔ ∀ l : Ultrafilter X, PartitionPrime l →
          ∃ x : X, (l : Filter X) ≤ 𝓝 x) := by
  sorry

end OMA.S_mo_368291
