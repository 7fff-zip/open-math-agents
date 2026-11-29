import Mathlib

/-!
# A068780

Composite numbers `n` for which `n+1` is also composite.
-/

namespace OMA.S_oeis_a068780

/-- A natural number greater than one that is not prime. -/
def IsComposite (n : ℕ) : Prop :=
  1 < n ∧ ¬ n.Prime

/-- The defining predicate of A068780. -/
def InSeq (n : ℕ) : Prop :=
  IsComposite n ∧ IsComposite (n + 1)

/-- The number of terms of A068780 not exceeding `N`. -/
noncomputable def countUpTo (N : ℕ) : ℕ := by
  classical
  exact ((Finset.Icc 1 N).filter InSeq).card

/--
The counting function of A068780 is
`x - 2 x / log x + O(x / log x ^ 2)`.
-/
theorem main :
    ∃ C : ℝ,
      ∀ᶠ N : ℕ in Filter.atTop,
        |(countUpTo N : ℝ) -
            ((N : ℝ) - 2 * (N : ℝ) / Real.log (N : ℝ))| ≤
          C * ((N : ℝ) / Real.log (N : ℝ) ^ 2) := by
  sorry

end OMA.S_oeis_a068780
