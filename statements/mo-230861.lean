import Mathlib

/-!
# Solvable Lie algebra whose nilradical is not characteristic

Source: https://mathoverflow.net/questions/230861
Credit: @xor2k

The question (MathOverflow 230861) reads:
  Say that an ideal in a Lie algebra is characteristic if it is invariant under every derivation
  of the algebra.
  It is well known that the nilradical of a finite-dimensional Lie algebra over a field of
  characteristic $p > 0$ need not be characteristic, but is there an example of a solvable
  finite-dimensional Lie algebra with non-characteristic nilradical?

`main` is the claim that such an example exists (the answer yes).

Reading choices:
* The Lie algebra is over a field `K` of characteristic `p > 0` (`CharP K p` with `p` prime), as
  in the sentence of the question; it is finite-dimensional and solvable
  (`LieAlgebra.IsSolvable`).
* The nilradical is the largest nilpotent ideal: an ideal `N` that is nilpotent as a Lie algebra
  (`LieRing.IsNilpotent N`) and contains every ideal that is nilpotent as a Lie algebra
  (`IsNilradical`). In finite dimension it exists and is unique, so asking for some `N` with this
  property is the same as speaking of the nilradical. (Mathlib's `LieAlgebra.maxNilpotentIdeal`
  is a different notion, the largest ideal on which `L` acts nilpotently by the adjoint action,
  so it is not used.)
* Non-characteristic: some derivation `D` of `L` (a `LieDerivation K L L`) maps some element of
  the nilradical outside the nilradical.
-/

namespace OMA.S_mo_230861

/-- `N` is the nilradical of `L`: a nilpotent ideal containing every nilpotent ideal. -/
def IsNilradical {K L : Type} [Field K] [LieRing L] [LieAlgebra K L] (N : LieIdeal K L) :
    Prop :=
  LieRing.IsNilpotent N ∧ ∀ I : LieIdeal K L, LieRing.IsNilpotent I → I ≤ N

/-- There is a solvable finite-dimensional Lie algebra over a field of positive characteristic
whose nilradical is not invariant under all derivations. -/
theorem main : ∃ (p : ℕ) (K : Type) (_ : Field K) (_ : CharP K p) (L : Type) (_ : LieRing L)
    (_ : LieAlgebra K L), p.Prime ∧ FiniteDimensional K L ∧ LieAlgebra.IsSolvable L ∧
    ∃ N : LieIdeal K L, IsNilradical N ∧
      ∃ D : LieDerivation K L L, ∃ x ∈ N, D x ∉ N := by
  sorry

end OMA.S_mo_230861
