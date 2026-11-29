import Mathlib

/-!
# MathOverflow 423065: a finite group with exactly one conjugacy class of subgroups of each of two types

Source: https://mathoverflow.net/questions/423065
Credit: Sudharsan Rajendiran

The question asks: given two nonisomorphic finite groups `A` and `B`, is it always possible to
construct a (larger) finite group `G` with exactly one conjugacy class of subgroups isomorphic to
`A` and exactly one conjugacy class of subgroups isomorphic to `B`?

The question has no answers and states no conjectured answer; we state the positive answer, as the
question is phrased. The word larger only expresses that `G` contains copies of `A` and `B`, which
is implied by the conditions, so no strict size condition is imposed.

Conventions: groups live in `Type`; a subgroup `K` of `G` is isomorphic to `A` if `Nonempty (K ≃* A)`;
two subgroups are conjugate if one is the image of the other under an inner automorphism
`MulAut.conj g`. Exactly one conjugacy class means: such a subgroup exists, and all such subgroups
are conjugate to it.
-/

namespace OMA.S_mo_423065

/-- `G` has exactly one conjugacy class of subgroups isomorphic to `A`. -/
def UniqueClass (G : Type) [Group G] (A : Type) [Group A] : Prop :=
  ∃ H : Subgroup G, Nonempty (H ≃* A) ∧
    ∀ K : Subgroup G, Nonempty (K ≃* A) → ∃ g : G, K = H.map (MulAut.conj g).toMonoidHom

theorem main :
    ∀ (A B : Type) [Group A] [Group B] [Finite A] [Finite B], IsEmpty (A ≃* B) →
      ∃ (G : Type) (_ : Group G) (_ : Finite G), UniqueClass G A ∧ UniqueClass G B := by
  sorry

end OMA.S_mo_423065
