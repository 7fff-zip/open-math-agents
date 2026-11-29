import Mathlib

/-!
# Prime congruent numbers p ≡ 1 mod 8 are reflecting congruent (conjecture)

Source: https://arxiv.org/abs/2207.02509
Credit: @max-otc

Conjecture: every prime congruent number p ≡ 1 (mod 8) is a reflecting congruent number.
Conventions: a positive integer n is congruent if it is the area of a rational right triangle with positive sides.
n is reflecting congruent (type (2,2)) if n is the average of two distinct rational squares a^2, b^2,
and their distance a^2 - b^2 (taking a^2 > b^2 by symmetry) equals 2 c^2 with c a nonzero rational.
Not stated here: the proved results (p ≡ 5 mod 8, infinitude of square-free examples, gcd(k,m) ≥ 3).
-/

namespace OMA.S_arxiv_2207_02509

/-- `n` is a congruent number: the area of a rational right triangle with positive sides. -/
def IsCongruent (n : ℕ) : Prop :=
  ∃ x y z : ℚ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x ^ 2 + y ^ 2 = z ^ 2 ∧ x * y / 2 = (n : ℚ)

/-- `n` is reflecting of type (2,2): the average of two distinct rational squares `a^2`, `b^2`,
with `a^2 - b^2 = 2 c^2` for a nonzero rational `c`. -/
def IsReflectingCongruent (n : ℕ) : Prop :=
  ∃ a b c : ℚ, c ≠ 0 ∧ a ^ 2 ≠ b ^ 2 ∧ (a ^ 2 + b ^ 2) / 2 = (n : ℚ) ∧ a ^ 2 - b ^ 2 = 2 * c ^ 2

theorem main : ∀ p : ℕ, p.Prime → p % 8 = 1 → IsCongruent p → IsReflectingCongruent p := by
  sorry

end OMA.S_arxiv_2207_02509
