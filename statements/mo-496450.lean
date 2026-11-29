import Mathlib

/-!
# MathOverflow 496450: positive rank of `y^2 = x^3 - a_k^2` via the Pell equation

Source: https://mathoverflow.net/questions/496450
Credit: Sudharsan Rajendiran

Let `a_k + b_k √3 = (2 + √3)^k`, so `a_k^2 - 3 b_k^2 = 1`. The point
`(a_k^2 + b_k^2, ± b_k (3 a_k^2 - b_k^2))` lies on `E_k : y^2 = x^3 - a_k^2`. The asker believes
that `E_k` always has positive rank over `ℚ`. We state this for every `k ≥ 1` (for `k = 0`,
`a_0 = 1` and `y^2 = x^3 - 1` has rank `0`).

Conventions: `E_k` is the Weierstrass curve with `a₁ = a₂ = a₃ = a₄ = 0`, `a₆ = -a_k^2` over
`ℚ`; positive rank means its group of rational points (`WeierstrassCurve.Affine.Point`, which
includes the point at infinity) has an element of infinite order (`addOrderOf P = 0`). The
added variant `y^2 = x^3 - a_k` is not included: a search found no small rational point for
`a_4 = 97`, so we could not confirm it.
-/

namespace OMA.S_mo_496450

/-- The pair `(a_k, b_k)` with `a_k + b_k √3 = (2 + √3)^k`. -/
def pell : ℕ → ℕ × ℕ
  | 0 => (1, 0)
  | k + 1 => (2 * (pell k).1 + 3 * (pell k).2, (pell k).1 + 2 * (pell k).2)

/-- The Mordell curve `E_k : y^2 = x^3 - a_k^2` over `ℚ`. -/
def E (k : ℕ) : WeierstrassCurve ℚ :=
  { a₁ := 0, a₂ := 0, a₃ := 0, a₄ := 0, a₆ := -(((pell k).1 : ℚ) ^ 2) }

theorem main :
    ∀ k : ℕ, 1 ≤ k → ∃ P : (E k).toAffine.Point, addOrderOf P = 0 := by
  sorry

end OMA.S_mo_496450
