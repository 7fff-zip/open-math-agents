import Mathlib

/-!
# Interval topology on the poset of proper coverings

Source: https://mathoverflow.net/questions/259740
-/

namespace OMA.S_mo_259740

universe u

structure Covering (X : Type u) where
  blocks : Set (Set X)
  nonempty_block : ∀ s ∈ blocks, s.Nonempty
  covers : ∀ x : X, ∃ s ∈ blocks, x ∈ s
  incomparable : ∀ s ∈ blocks, ∀ t ∈ blocks, s ⊆ t → s = t

instance {X : Type u} : PartialOrder (Covering X) where
  le A B := ∀ s ∈ A.blocks, ∃ t ∈ B.blocks, s ⊆ t
  le_refl A s hs := ⟨s, hs, fun _ hx => hx⟩
  le_trans A B C hAB hBC s hs := by
    obtain ⟨t, ht, hst⟩ := hAB s hs
    obtain ⟨r, hr, htr⟩ := hBC t ht
    exact ⟨r, hr, hst.trans htr⟩
  le_antisymm A B hAB hBA := by
    suffices h : A.blocks = B.blocks by
      cases A
      cases B
      cases h
      rfl
    apply Set.Subset.antisymm
    · intro s hs
      obtain ⟨t, ht, hst⟩ := hAB s hs
      obtain ⟨r, hr, htr⟩ := hBA t ht
      have hsr := A.incomparable s hs r hr (hst.trans htr)
      have hst' := Set.Subset.antisymm hst (hsr ▸ htr)
      exact hst'.symm ▸ ht
    · intro s hs
      obtain ⟨t, ht, hst⟩ := hBA s hs
      obtain ⟨r, hr, htr⟩ := hAB t ht
      have hsr := B.incomparable s hs r hr (hst.trans htr)
      have hst' := Set.Subset.antisymm hst (hsr ▸ htr)
      exact hst'.symm ▸ ht

abbrev intervalTopology (X : Type u) : TopologicalSpace (Covering X) :=
  TopologicalSpace.generateFrom
    {U | (∃ D : Covering X, U = {C | ¬ C ≤ D}) ∨
         (∃ D : Covering X, U = {C | ¬ D ≤ C})}

theorem main : ∀ X : Type u, Infinite X → @T2Space (Covering X) (intervalTopology X) := by sorry

end OMA.S_mo_259740
