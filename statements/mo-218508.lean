import Mathlib

/-!
# Large planar sets contain the vertices of a unit-area triangle

Source: https://mathoverflow.net/questions/218508
Credit: @jarrettbranch

The question discusses a problem of Erdős: *Does there exist a constant c > 0 such that every
subset A of the plane of area more than c contains the vertices of a triangle of unit area?* The
asker assumes `A` measurable (there are non-measurable counterexamples).

Conventions:
* The plane is `ℝ × ℝ` with Lebesgue measure `volume`; `A` is measurable with `volume A > c`.
* The area of the triangle `p, q, r` is `|(q - p) × (r - p)| / 2`.
* `main` states the affirmative answer.
-/

namespace OMA.S_mo_218508

open MeasureTheory

/-- Twice the signed area of the triangle `p, q, r`. -/
def cross (p q r : ℝ × ℝ) : ℝ := (q.1 - p.1) * (r.2 - p.2) - (r.1 - p.1) * (q.2 - p.2)

/-- The question of Erdős in mo-218508, in the affirmative. -/
theorem main : ∃ c : ℝ, 0 < c ∧ ∀ A : Set (ℝ × ℝ), MeasurableSet A → ENNReal.ofReal c < volume A →
    ∃ p ∈ A, ∃ q ∈ A, ∃ r ∈ A, |cross p q r| / 2 = 1 := by
  sorry

end OMA.S_mo_218508
