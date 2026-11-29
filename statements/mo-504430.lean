import Mathlib

/-!
# MathOverflow 504430: characterizing nonzero integers by a two-variable polynomial

Source: https://mathoverflow.net/questions/504430
Credit: Sudharsan Rajendiran

Z.-W. Sun asks whether there is a polynomial `P(x,y) ∈ ℤ[x,y]` such that an integer `m` is nonzero if
and only if `P(m,z) = 0` for some integer `z` (with one extra variable `z ∈ ℕ` this is easy:
`m^2 - z - 1 = 0`; Tung's identity `m = (2x+1)(3y+1)` uses two integer variables). We state the
existence of such a polynomial, i.e. an affirmative answer to the question as asked.

Conventions: `P` is an `MvPolynomial (Fin 2) ℤ` in the variables `x = X 0`, `y = X 1`, and `P(m,z)` is
`MvPolynomial.eval ![m, z] P`.
-/

namespace OMA.S_mo_504430

/-- `P` defines the nonzero integers: `m ≠ 0` iff `P(m,z) = 0` for some integer `z`. -/
def DefinesNonzero (P : MvPolynomial (Fin 2) ℤ) : Prop :=
  ∀ m : ℤ, m ≠ 0 ↔ ∃ z : ℤ, MvPolynomial.eval ![m, z] P = 0

theorem main : ∃ P : MvPolynomial (Fin 2) ℤ, DefinesNonzero P := by
  sorry

end OMA.S_mo_504430
