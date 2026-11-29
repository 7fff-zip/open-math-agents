import Mathlib

/-!
# Compactness of projective and inductive limits of topological groups

Source: https://mathoverflow.net/questions/115016

Projective limits of compact Hausdorff groups are compact in the product
topology. For inductive limits in topological groups, the ascending chain
of finite coordinate subgroups of the countable direct sum of groups
of order two has a noncompact limit in the final topology.
-/

namespace OMA.S_mo_115016

theorem main :
    (∀ (I : Type) [Preorder I] (G : I → Type)
      [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)]
      [∀ i, IsTopologicalGroup (G i)] [∀ i, CompactSpace (G i)] [∀ i, T2Space (G i)]
      (f : ∀ i j, i ≤ j → G j →* G i),
      (∀ i j h, Continuous (f i j h)) →
      IsCompact {x : ∀ i, G i | ∀ i j (h : i ≤ j), f i j h (x j) = x i}) ∧
    (let V := ℕ →₀ ZMod 2
     letI : TopologicalSpace V := ⊥
     ∃ K : ℕ → AddSubgroup V,
       Monotone K ∧ (∀ n, IsCompact (K n : Set V)) ∧
       (∀ v : V, ∃ n, v ∈ K n) ∧
       (∀ U : Set V, IsOpen U ↔
         ∀ n, IsOpen ((fun x : K n => (x : V)) ⁻¹' U)) ∧ ¬CompactSpace V) := by
  sorry

end OMA.S_mo_115016
