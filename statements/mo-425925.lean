import Mathlib

/-!
# The "smallest" open Diophantine equation y(x^3 - y) = z^3 + 3

Source: https://mathoverflow.net/questions/425925
Credit: @jarrettbranch

The question concerns the equation `y(x^3 - y) = z^3 + 3`, found by Grechuk to be the "smallest"
open Diophantine equation (equivalently: are there two integers whose sum is a cube and whose
product is three more than a cube?). The asker derives congruence conditions on `y` that no
`y ≤ 1000` satisfies, which would show that there is no solution.

Conventions:
* Unknowns are integers. `main` states that there is no integer solution (the conclusion the
  asker's approach aims at). The intermediate conditions on `y` are not formalized.
-/

namespace OMA.S_mo_425925

/-- `y(x^3 - y) = z^3 + 3` has no integer solutions. -/
theorem main : ∀ x y z : ℤ, y * (x ^ 3 - y) ≠ z ^ 3 + 3 := by
  sorry

end OMA.S_mo_425925
