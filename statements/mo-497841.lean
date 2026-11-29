import Mathlib

/-!
# MathOverflow 497841: cancellation of exponents for bounded posets

Source: https://mathoverflow.net/questions/497841
Credit: Sudharsan Rajendiran

For posets `E` and `X`, `E^X` is the poset of order-preserving maps `X → E`, ordered pointwise.
The question (related to Problem 12.1(iv) of Jonsson and McKenzie, 1982) asks: if `A`, `B`, `C` are
bounded posets with `A^C ≅ B^C` and every totally ordered subset of `C` is finite (equivalently, `C`
satisfies ACC and DCC), must `A ≅ B`? We state the affirmative answer.

Conventions: posets are types with `PartialOrder` and `BoundedOrder` (a least and a greatest
element); `E^X` is `X →o E` with Mathlib's pointwise order; order isomorphism is `≃o`; totally
ordered subsets are sets `s` with `IsChain (· ≤ ·) s`.
-/

namespace OMA.S_mo_497841

/-- Every totally ordered subset of `C` is finite. -/
def ChainsFinite (C : Type) [PartialOrder C] : Prop :=
  ∀ s : Set C, IsChain (· ≤ ·) s → s.Finite

theorem main :
    ∀ (A B C : Type) [PartialOrder A] [BoundedOrder A] [PartialOrder B] [BoundedOrder B]
      [PartialOrder C] [BoundedOrder C], ChainsFinite C →
      Nonempty ((C →o A) ≃o (C →o B)) → Nonempty (A ≃o B) := by
  sorry

end OMA.S_mo_497841
