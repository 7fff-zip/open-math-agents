import Mathlib

/-!
# OEIS A273302: existence of the least x (Lagrange four-square refinement)

Source: https://oeis.org/A273302

Credit: @max-otc

Claim: a(n) always exists, i.e. every n ≥ 0 can be written as x^2 + y^2 + z^2 + w^2
with x, y, z, w nonnegative integers and x + 3*y + 5*z a perfect square.
This is Part (i) of the conjecture in A271518, as cited in the comment.
Convention: n ranges over all natural numbers starting at 0 (the OEIS offset).
Not stated here: the data values of the sequence itself.
-/

namespace OMA.S_oeis_a273302

theorem main : ∀ n : ℕ, ∃ x y z w : ℕ,
    n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) := by
  sorry

end OMA.S_oeis_a273302
