import Mathlib

/-!
# Groups that are not automorphism groups

Source: https://mathoverflow.net/questions/217462
Problem by Ali Taghavi (MathOverflow; CC BY-SA 3.0).

The question collects groups that cannot be realized as one of several kinds of
symmetry groups. Item 5 asks for a group that is not isomorphic to the
automorphism group of any group. The additive group of the integers is such a
group, as noted in a comment by user1729.
-/

namespace OMA.S_mo_217462

/-- Item 5: there is a group (for instance `ℤ`) that is not isomorphic to the
automorphism group of any group. -/
theorem main : ∃ (G : Type) (_ : Group G), ∀ (H : Type) [Group H], IsEmpty (MulAut H ≃* G) := by
  sorry

end OMA.S_mo_217462
