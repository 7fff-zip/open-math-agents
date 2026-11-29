import Mathlib

/-!
# Real spectrum of a polynomial differential-difference operator

Source: https://mathoverflow.net/questions/181994

Question (MathOverflow 181994, 2014). For `m : ℕ` and a real parameter `w : ℝ`, consider the linear
map `T : span(1, x, ..., x^m) → span(1, x, ..., x^m)` defined on the monomial basis by
`T(x^k) = 2 w (k - m) x^{k+1} + (k^2 - k - w^2) x^k - 2 k w x^{k-1} + (k - k^2) x^{k-2}`.
Does `T` always have a purely real spectrum for every `m : ℕ` and every `w : ℝ`?

`main` states the affirmative answer: for every `m : ℕ` and `w : ℝ`, every complex root of the
characteristic polynomial of the matrix of `T` in the monomial basis `(1, x, ..., x^m)` has
imaginary part `0`.
-/

namespace OMA.S_mo_181994

/-- The `(m + 1) × (m + 1)` matrix of the linear operator `T` on `span(1, x, ..., x^m)` with
respect to the monomial basis `(1, x, ..., x^m)`: column `k` gives the coefficients of `T(x^k)`. -/
def Tmat (m : ℕ) (w : ℝ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  Matrix.of fun j k =>
    if j.val = k.val + 1 then 2 * w * ((k.val : ℝ) - (m : ℝ))
    else if j.val = k.val then (k.val : ℝ) ^ 2 - (k.val : ℝ) - w ^ 2
    else if j.val + 1 = k.val then -(2 * (k.val : ℝ) * w)
    else if j.val + 2 = k.val then (k.val : ℝ) - (k.val : ℝ) ^ 2
    else 0

/-- For every `m : ℕ` and `w : ℝ`, every complex eigenvalue of `Tmat m w` is real. -/
theorem main : ∀ (m : ℕ) (w : ℝ) (z : ℂ),
    z ∈ ((Tmat m w).map Complex.ofReal).charpoly.roots → z.im = 0 := by
  sorry

end OMA.S_mo_181994
