import Mathlib

/-!
# Does a positive-measure subset of the unit interval almost surely intersect a random translation of some countable subgroup of ℝ?

Source: https://mathoverflow.net/questions/210316 (Julian Newman, 28 June 2015).
Credit: @yhay81

The question: let `A ⊆ [0,1]` be a Borel set of positive Lebesgue measure. Does there
necessarily exist a countable subgroup `G` of `ℝ` such that the set
`{t ∈ [0,1] : (t + G) ∩ A ≠ ∅}` has Lebesgue measure `1`?

Stated here is exactly this claim, with `(t + G) ∩ A ≠ ∅` written as `∃ g ∈ G, t + g ∈ A`
and Lebesgue measure as `volume` on `ℝ`.
-/

namespace OMA.S_mo_210316

open MeasureTheory

/-- Every Borel set `A ⊆ [0,1]` of positive Lebesgue measure admits a countable subgroup `G` of
`ℝ` such that `{t ∈ [0,1] : (t + G) ∩ A ≠ ∅}` has Lebesgue measure `1`. -/
theorem main :
    ∀ A : Set ℝ, A ⊆ Set.Icc 0 1 → MeasurableSet A → 0 < volume A →
      ∃ G : AddSubgroup ℝ, (G : Set ℝ).Countable ∧
        volume {t ∈ Set.Icc (0 : ℝ) 1 | ∃ g ∈ G, t + g ∈ A} = 1 := by
  sorry

end OMA.S_mo_210316
