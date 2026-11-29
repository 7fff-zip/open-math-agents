import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# First Betti number of finitely non-co-Hopfian groups

Source: https://mathoverflow.net/questions/417447 (SDUer, 4 March 2022).
Credit: @yhay81

Let `G` be a finitely generated group which is finitely non-co-Hopfian: there is an injective
homomorphism `i : G → G` with `1 < [G : i(G)] < ∞`. The question asks whether the first Betti
number `b₁(G)` is then always positive, i.e. whether the free part of the abelianization of `G`
has positive rank.

Here the rank of the free part of the abelianization is `Module.rank ℤ` of the abelianization
(written additively); torsion elements contribute nothing to it. In Mathlib `Subgroup.index` is
`0` for subgroups of infinite index, so `1 < i.range.index` says exactly that the index is finite
and greater than `1`.
-/

namespace OMA.S_mo_417447

/-- Every finitely generated group admitting an injective endomorphism whose image has finite
index greater than `1` has positive first Betti number. -/
theorem main :
    ∀ (G : Type) [Group G], Group.FG G →
      (∃ i : G →* G, Function.Injective i ∧ 1 < i.range.index) →
      0 < Module.rank ℤ (Additive (Abelianization G)) := by
  sorry

end OMA.S_mo_417447
