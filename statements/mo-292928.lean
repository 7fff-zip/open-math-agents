import Mathlib

/-!
# Principal ideals inside a double annihilator

Source: https://mathoverflow.net/questions/292928

Question (MathOverflow 292928, 2018). Let `I` and `J` be ideals of a commutative ring `R` with
`I ⊆ Ann_R(Ann_R(J))` and `I` principal. Under which conditions on `I` or `J` can one deduce
`I ⊆ J`?

`main` states the answer given in the comments: the implication holds for every principal
ideal `I` exactly when `J = Ann_R(Ann_R(J))`. (One always has `J ⊆ Ann_R(Ann_R(J))`; if the
inclusion is strict, any `t ∈ Ann_R(Ann_R(J)) \ J` gives the principal ideal `I = (t)` for which
the conclusion fails.)

Conventions:
* `Ann_R(J)` is `Submodule.annihilator J`, viewing the ideal `J` as a submodule of `R`.
-/

namespace OMA.S_mo_292928

/-- For an ideal `J` of a commutative ring, every principal ideal contained in
`Ann(Ann(J))` is contained in `J` if and only if `J = Ann(Ann(J))`. -/
theorem main :
    ∀ (R : Type) [CommRing R] (J : Ideal R),
      (∀ I : Ideal R, I.IsPrincipal →
          I ≤ Submodule.annihilator (Submodule.annihilator J : Ideal R) → I ≤ J) ↔
        Submodule.annihilator (Submodule.annihilator J : Ideal R) = J := by
  sorry

end OMA.S_mo_292928
