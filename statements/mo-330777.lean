import Mathlib

/-!
# Jordan decomposition of linear operators

Source: https://mathoverflow.net/questions/330777

A Lie subalgebra of the endomorphisms of a finite-dimensional vector space
over an algebraically closed field of characteristic zero need not contain
the commuting Jordan decomposition of each of its elements.
-/

namespace OMA.S_mo_330777

local instance {K V : Type} [Field K] [AddCommGroup V] [Module K V] :
    LieRing (Module.End K V) := LieRing.ofAssociativeRing

theorem main :
    ¬ ∀ (K : Type) [Field K] [IsAlgClosed K] [CharZero K]
        (V : Type) [AddCommGroup V] [Module K V] [FiniteDimensional K V]
        (g : LieSubalgebra K (Module.End K V)) (f s n : Module.End K V),
      f ∈ g → f = s + n → Commute s n → s.IsSemisimple → IsNilpotent n →
      s ∈ g ∧ n ∈ g := by
  sorry

end OMA.S_mo_330777
