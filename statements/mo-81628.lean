import Mathlib

/-!
# Is the radical of a homogeneous ideal homogeneous?

Source: https://mathoverflow.net/questions/81628

Question (MathOverflow 81628). Let `M` be a monoid, `S` an `M`-graded commutative `R`-algebra and
`I ⊆ S` a homogeneous ideal. Is the radical `√I` homogeneous? (For `M = ℕ`, and more generally for
totally ordered cancellative monoids, the usual argument shows that it is.)

`main` states the answer to this question for arbitrary commutative monoids: no. It is not true
that for every commutative monoid `M`, every commutative ring `R`, every `M`-graded commutative
`R`-algebra `S` and every homogeneous ideal `I` of `S`, the radical of `I` is homogeneous.

Conventions: the grading is a family `𝒜 : M → Submodule R S` with `GradedAlgebra 𝒜`, and
homogeneity of an ideal is Mathlib's `Ideal.IsHomogeneous 𝒜`.
-/

namespace OMA.S_mo_81628

/-- The radical of a homogeneous ideal need not be homogeneous. -/
theorem main :
    ¬ ∀ (M R S : Type) [AddCommMonoid M] [DecidableEq M] [CommRing R] [CommRing S] [Algebra R S]
      (𝒜 : M → Submodule R S) [GradedAlgebra 𝒜] (I : Ideal S),
      I.IsHomogeneous 𝒜 → I.radical.IsHomogeneous 𝒜 := by
  sorry

end OMA.S_mo_81628
