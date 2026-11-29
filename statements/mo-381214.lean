import Mathlib

/-!
# Rationally distanced sets accumulating on a segment

Source: https://mathoverflow.net/questions/381214
Credit: @jarrettbranch

A set `S ⊆ ℝ^2` is rationally distanced if all distances between its points are rational (the
Erdős–Ulam problem asks for a dense such set). A set `X ⊆ ℝ^2` is good if there is a rationally
distanced `S ⊆ ℝ^2 \ closure(X)` such that every `x ∈ X` is a limit point of `S`. The first
question: *Is [0,1] × {0} good?*

Conventions:
* The plane is `EuclideanSpace ℝ (Fin 2)` with its Euclidean distance; `X = [0,1] × {0}` is the set
  of points with first coordinate in `[0,1]` and second coordinate `0` (a closed set).
* Since `S` avoids `X`, "`x` is a limit point of `S`" is `x ∈ closure S`.
* `main` states the affirmative answer to the first question. (The other questions are not
  formalized.)
-/

namespace OMA.S_mo_381214

/-- The segment `[0,1] × {0}`. -/
def X : Set (EuclideanSpace ℝ (Fin 2)) := {p | p 0 ∈ Set.Icc (0 : ℝ) 1 ∧ p 1 = 0}

/-- The first question of mo-381214, in the affirmative. -/
theorem main : ∃ S : Set (EuclideanSpace ℝ (Fin 2)), S ∩ X = ∅ ∧
    (∀ s ∈ S, ∀ t ∈ S, ∃ q : ℚ, dist s t = q) ∧ X ⊆ closure S := by
  sorry

end OMA.S_mo_381214
