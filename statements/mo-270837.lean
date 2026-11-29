import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# When does a projection commute with an element?

Source: https://mathoverflow.net/questions/270837 (ABB, 2017-05-27)
Credit: @yhay81

The question asks whether, for a projection `p` and an element `a` of a Baer *-ring
with `a^n a^{*n} p = p` and `a^{*n} a^n p = p` for all `n ≥ 0`, one can conclude
`a p = p a`, and claims that this holds in `B(H)`, the bounded operators on a Hilbert
space. This file states the `B(H)` claim from the question. The comments note that a
unitary `a` satisfies both hypotheses for every `p`, and give the rotation of the
plane with the projection onto the x-axis as a counterexample.
-/

namespace OMA.S_mo_270837

theorem main : ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (a p : H →L[ℂ] H), IsStarProjection p →
    (∀ n : ℕ, a ^ n * star a ^ n * p = p) →
    (∀ n : ℕ, star a ^ n * a ^ n * p = p) →
    a * p = p * a := by
  sorry

end OMA.S_mo_270837
