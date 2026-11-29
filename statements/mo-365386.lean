import Mathlib

/-!
# Infinite uniform dimension ⇒ infinitely many idempotents in a localization of a quotient

Source: https://mathoverflow.net/questions/365386 (Sara W.W, 11 July 2020).
Credit: @yhay81

The question: let `R` be a commutative ring with `1` whose uniform dimension is infinite,
equivalently `sup {k | R contains a direct sum of k nonzero ideals} = ∞`. How can one construct an
ideal `I` of `R` and an element `r ∈ R \ I` such that the localization `(R/I)_{r+I}` of `R/I` at the
powers of `r + I` has infinitely many idempotents?

Stated here is the claim the question takes for granted: every such ring has such `I` and `r`.
"`R` contains a direct sum of `k` nonzero ideals" is written as a family of `k` nonzero ideals
that is independent (`iSupIndep`), so that their sum is direct. The localization at the powers of
`r + I` is `Localization.Away (Ideal.Quotient.mk I r)`.
-/

namespace OMA.S_mo_365386

/-- Every commutative ring of infinite uniform dimension has an ideal `I` and an element
`r ∉ I` such that `(R/I)_{r+I}` has infinitely many idempotents. -/
theorem main :
    ∀ (R : Type) [CommRing R],
      (∀ k : ℕ, ∃ J : Fin k → Ideal R, (∀ i, J i ≠ ⊥) ∧ iSupIndep J) →
        ∃ (I : Ideal R) (r : R), r ∉ I ∧
          {e : Localization.Away (Ideal.Quotient.mk I r) | IsIdempotentElem e}.Infinite := by
  sorry

end OMA.S_mo_365386
