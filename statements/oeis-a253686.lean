import Mathlib

/-!
# OEIS A253686: finiteness of q with small integer triangle area in Z[sqrt q]

Source: https://oeis.org/A253686

Credit: @max-otc

Claim: for each integer A with 1 ≤ A < 6, the set of squarefree q such that some triangle with
sides in Z[sqrt q] has area exactly A is finite.
Conventions: sides are real numbers a + b*sqrt q with a, b integers, all positive; area by Heron's
formula, expressed as 16 A^2 = (x+y+z)(-x+y+z)(x-y+z)(x+y-z). A positive value of this product with
positive sides forces the triangle inequalities. Squarefree q includes q = 1.
Not stated here: the consequence a(n) = 6 for n > 384 (stated in the comments, not as the conjecture).
-/

namespace OMA.S_oeis_a253686

/-- Sixteen times the squared Heron area of a triangle with side lengths x, y, z. -/
noncomputable def heron16 (x y z : ℝ) : ℝ :=
  (x + y + z) * (-x + y + z) * (x - y + z) * (x + y - z)

/-- The real number a + b * sqrt q, an element of Z[sqrt q]. -/
noncomputable def elt (q : ℕ) (a b : ℤ) : ℝ := (a : ℝ) + (b : ℝ) * Real.sqrt (q : ℝ)

/-- There is a nondegenerate triangle with sides in Z[sqrt q] and area exactly A. -/
def HasTriangle (q A : ℕ) : Prop :=
  ∃ a b c d e f : ℤ,
    0 < elt q a b ∧ 0 < elt q c d ∧ 0 < elt q e f ∧
    heron16 (elt q a b) (elt q c d) (elt q e f) = 16 * (A : ℝ) ^ 2

theorem main : ∀ A : ℕ, 1 ≤ A → A < 6 →
    {q : ℕ | Squarefree q ∧ HasTriangle q A}.Finite := by
  sorry

end OMA.S_oeis_a253686
