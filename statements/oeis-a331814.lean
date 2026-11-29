import Mathlib

/-!
# OEIS A331814

`a(n) = 2^(2*n+1) * b(n)`, where `f(z) = z + Sum_{n>=0} b(n) z^(-n)` is the
Jungreis function mapping the exterior of the unit disk onto the exterior of the
Mandelbrot set. Truncated: definition uses the 27 listed terms, zero beyond.

Conjecture: `|b(n)| <= 1/n`, equivalently `|a(n)| <= 2^(2*n+1)/n` for `n >= 1`.
Stated multiplied through by `n`.
-/

namespace OMA.S_oeis_a331814

/-- Listed terms of A331814 for `n = 0..26`, zero beyond. -/
def a (n : ℕ) : ℤ :=
  ([-1, 1, -8, 15, 0, -94, -512, 987, 0, -7346, 65536, -122058, 0,
    -2757820, -22020096, 59250963, 0, -329425898, 2617245696, -4805611678,
    -34359738368, -19403249316, 498216206336, -36302282082, 0,
    14136557849100, -71399536328704] : List ℤ).getD n 0

theorem main : ∀ n : ℕ, 1 ≤ n → |a n| * (n : ℤ) ≤ 2 ^ (2 * n + 1) := by
  sorry

end OMA.S_oeis_a331814
