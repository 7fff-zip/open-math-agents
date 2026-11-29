import Mathlib

/-!
# Partition regularity in the squares

Source: https://mathoverflow.net/questions/222646
Credit: Sudharsan Rajendiran

A linear equation `c_1 x_1 + ... + c_s x_s = 0` is partition regular if for every finite coloring
of the positive integers there is a monochromatic solution; by Rado's theorem this happens iff some
nonempty subset of the `c_i` sums to `0`. It is partition regular in the squares if moreover the
monochromatic solution can be chosen with every `x_i` a perfect square, i.e. the equation
`c_1 y_1^2 + ... + c_s y_s^2 = 0` has a solution with `y_1^2, ..., y_s^2` of one color. Question 1
of the post asks: is there a partition regular equation that is not partition regular in the
squares? We state Question 1 with the affirmative answer (the post presumes yes). Question 2 of the
post is not formalized here.

Conventions: coefficients `c : Fin s → ℤ` are nonzero; a coloring with `r` colors is
`χ : ℕ → Fin r` (only its values on positive integers matter); solutions consist of positive
integers, not necessarily distinct.
-/

namespace OMA.S_mo_222646

/-- `∑ c_i x_i = 0` is partition regular over the positive integers. -/
def PR (s : ℕ) (c : Fin s → ℤ) : Prop :=
  ∀ (r : ℕ) (χ : ℕ → Fin r), ∃ x : Fin s → ℕ, (∀ i, 0 < x i) ∧
    (∀ i j, χ (x i) = χ (x j)) ∧ ∑ i, c i * (x i : ℤ) = 0

/-- `∑ c_i x_i = 0` is partition regular in the squares: every finite coloring has a
monochromatic solution consisting of perfect squares `x_i = y_i^2`. -/
def PRSq (s : ℕ) (c : Fin s → ℤ) : Prop :=
  ∀ (r : ℕ) (χ : ℕ → Fin r), ∃ y : Fin s → ℕ, (∀ i, 0 < y i) ∧
    (∀ i j, χ (y i ^ 2) = χ (y j ^ 2)) ∧ ∑ i, c i * ((y i : ℤ) ^ 2) = 0

theorem main :
    ∃ (s : ℕ) (c : Fin s → ℤ), (∀ i, c i ≠ 0) ∧ PR s c ∧ ¬ PRSq s c := by
  sorry

end OMA.S_mo_222646
