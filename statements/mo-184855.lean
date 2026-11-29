import Mathlib

/-!
# A proof from Lang's undergraduate analysis

Source: https://mathoverflow.net/questions/184855 (user178255, 20 October 2014).
Credit: @yhay81

The question quotes the proof of Proposition 2.3 on p. 580 of Lang's *Undergraduate Analysis*
(2nd edition) and asks, as its first question, why the step `∂A = ∂Ā` holds for an admissible
set `A` in `ℝ^n`. In Lang's book an admissible set is a bounded set whose boundary is negligible.
For a bounded set the boundary is compact, so it is negligible in Lang's sense (coverable by
finitely many cubes of arbitrarily small total volume) exactly when its Lebesgue measure is `0`.

Stated here is the step itself: for every `n` and every bounded set `A ⊆ ℝ^n` whose boundary
has Lebesgue measure zero, the boundary of `A` equals the boundary of its closure. `ℝ^n` is
`Fin n → ℝ` with its product topology and Lebesgue measure.

Not stated here: the second question (why the step is needed in the proof) and the rest of
Lang's Proposition 2.3 (about the `C^1` map `f`), which do not have a yes/no answer.
-/

namespace OMA.S_mo_184855

open MeasureTheory

/-- Every admissible set `A ⊆ ℝ^n` (bounded, with boundary of measure zero) satisfies
`∂A = ∂Ā`. -/
theorem main :
    ∀ (n : ℕ) (A : Set (Fin n → ℝ)), Bornology.IsBounded A → volume (frontier A) = 0 →
      frontier A = frontier (closure A) := by
  sorry

end OMA.S_mo_184855
