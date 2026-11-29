import Mathlib

/-!
# Complete rings and modules(topologically)

Source: https://mathoverflow.net/questions/128181
Credit: @xor2k

The question (MathOverflow 128181) reads:
  In the a-adic topology, if M,N are A-modules, and N is the homomorphic image of M, can we
  prove that N is complete whenever M is? in other words, does completeness carries over to
  homomorphic images.

`main` is the claim that the answer is yes, in the following reading.

Reading choices:
* `A` is an arbitrary commutative ring and `a` an arbitrary ideal of `A`; no Noetherian or
  finiteness hypothesis is made, since the question makes none.
* `N` is a homomorphic image of `M`: there is a surjective `A`-linear map `M → N`.
* Complete in the `a`-adic topology is read in the standard sense of commutative algebra
  (Matsumura; Stacks Project, Tag 0317), which is Mathlib's `IsAdicComplete a M`: `M` is
  Hausdorff (the intersection of all `a^n M` is zero) and every `a`-adic Cauchy sequence
  converges, i.e. the canonical map from `M` to its `a`-adic completion is bijective.
  (If complete meant only that Cauchy sequences converge, without the Hausdorff condition,
  the answer would be yes for a trivial reason, since Cauchy sequences lift along surjections;
  that weaker notion is not the one stated.)
* All types live in `Type`.
-/

namespace OMA.S_mo_128181

/-- The claim of the question: an `A`-linear surjective image of an `a`-adically complete module
is `a`-adically complete. -/
theorem main : ∀ (A : Type) [CommRing A] (a : Ideal A) (M N : Type) [AddCommGroup M] [Module A M]
    [AddCommGroup N] [Module A N] (f : M →ₗ[A] N), Function.Surjective f →
    IsAdicComplete a M → IsAdicComplete a N := by
  sorry

end OMA.S_mo_128181
