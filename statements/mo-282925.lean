import Mathlib

/-!
# Antichains versus chains in bounded distributive lattices

Source: https://mathoverflow.net/questions/282925

Question (MathOverflow 282925). If `(L, ≤)` is a bounded distributive lattice, is it true that
for every antichain `A ⊆ L` there is a chain `C ⊆ L` such that `2 ^ |C| ≥ |A|`?

`main` states the answer: no. There are a bounded distributive lattice `L` and an antichain
`A ⊆ L` such that `2 ^ |C| < |A|` for every chain `C ⊆ L`; equivalently, the statement
"`|A| ≤ 2 ^ |C|` for some chain `C`, for every antichain `A` of every bounded distributive
lattice" is false.

Conventions: cardinalities are `Cardinal.mk` of the subsets (as types), chains are
`IsChain (· ≤ ·)` and antichains are `IsAntichain (· ≤ ·)`.
-/

namespace OMA.S_mo_282925

/-- Not every antichain of a bounded distributive lattice is bounded in size by `2 ^ |C|` for
some chain `C`. -/
theorem main :
    ¬ ∀ (L : Type) [DistribLattice L] [BoundedOrder L] (A : Set L), IsAntichain (· ≤ ·) A →
      ∃ C : Set L, IsChain (· ≤ ·) C ∧ Cardinal.mk A ≤ 2 ^ Cardinal.mk C := by
  sorry

end OMA.S_mo_282925
