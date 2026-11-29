import Mathlib

/-!
# About the nilpotency of a subgroup

Source: https://mathoverflow.net/questions/405877

Let `G` be a compact group and `𝒩` a family of closed normal subgroups of nilpotency class at
most `k` that is closed under finite intersections and has trivial intersection. Let `H` be a
closed abelian normal subgroup of `G`. The question asks whether `HN` is nilpotent of class at
most `k` for some `N ∈ 𝒩`. Nilpotency class at most `k` of a subgroup `K` is expressed as
`K.lowerCentralSeries k = ⊥` (the lower central series of `K`, computed in `G`). This file states that the answer is no in general.
-/

namespace OMA.S_mo_405877

theorem main : ¬ ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] (k : ℕ) (𝒩 : Set (Subgroup G)) (H : Subgroup G),
    (∀ N ∈ 𝒩, IsClosed (N : Set G) ∧ N.Normal ∧ N.lowerCentralSeries k = ⊥) →
    (∀ N ∈ 𝒩, ∀ M ∈ 𝒩, N ⊓ M ∈ 𝒩) →
    (⨅ N ∈ 𝒩, N) = ⊥ →
    IsClosed (H : Set G) → H.Normal → (∀ x ∈ H, ∀ y ∈ H, x * y = y * x) →
    ∃ N ∈ 𝒩, (H ⊔ N).lowerCentralSeries k = ⊥ := by
  sorry

end OMA.S_mo_405877
