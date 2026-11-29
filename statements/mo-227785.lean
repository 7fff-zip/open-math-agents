import Mathlib

/-!
# When do all annihilators of primitive idempotents intersect in {0}?

Source: https://mathoverflow.net/questions/227785 (Marcus Barão Camarão, CC BY-SA 3.0)

Question. For which class of rings (or commutative rings) `R` may I write: an element `a` of `R`
is zero iff for every primitive idempotent `e`, `e a` is zero? ... Maybe this is always?

`main` answers the last question: no, not always, not even for commutative rings.

Translation choices:
* a primitive idempotent is a nonzero idempotent `e` that is not the sum of two nonzero orthogonal
  idempotents (`f g = g f = 0`), the standard definition;
* "this is always" is the statement that every commutative ring `R` satisfies
  `∀ a, (∀ e primitive, e * a = 0) → a = 0` (the converse direction is trivial).
-/

namespace OMA.S_mo_227785

/-- `e` is a primitive idempotent: a nonzero idempotent that is not a sum of two nonzero
orthogonal idempotents. -/
def IsPrimitiveIdempotent {R : Type} [Ring R] (e : R) : Prop :=
  IsIdempotentElem e ∧ e ≠ 0 ∧
    ∀ f g : R, IsIdempotentElem f → IsIdempotentElem g → f * g = 0 → g * f = 0 →
      e = f + g → f = 0 ∨ g = 0

theorem main : ¬ ∀ (R : Type) [CommRing R] (a : R),
    (∀ e : R, IsPrimitiveIdempotent e → e * a = 0) → a = 0 := by
  sorry

end OMA.S_mo_227785
