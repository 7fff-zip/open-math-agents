import Mathlib

/-!
# Non-squareness of a sparse palindromic-like polynomial over fields of positive characteristic

Source: https://mathoverflow.net/questions/245085

Let `k` be a field of characteristic `p > 0`, `n > 2` an integer, and `b ∈ k` with
`b ≠ 0, 1, -1`. The question asks to prove that the polynomial
`f(x) = 1 - x + 2 b x^n - 2 b x^{n+1} - b^2 x^{2n-1} + 2 b^2 x^{2n} - b^2 x^{2n+1}
        - 2 b x^{3n-1} + 2 b x^{3n} - x^{4n-1} + x^{4n} ∈ k[x]`
is never a square of another polynomial in `k[x]`.
(In fact, this holds over any field `k` of any characteristic, and in particular for every
positive characteristic `p > 0`.)
-/

namespace OMA.S_mo_245085

open Polynomial

/-- The polynomial `f(x)` from MathOverflow 245085. -/
noncomputable def polyF {k : Type*} [CommRing k] (n : ℕ) (b : k) : Polynomial k :=
  1 - X + C (2 * b) * X ^ n - C (2 * b) * X ^ (n + 1)
    - C (b ^ 2) * X ^ (2 * n - 1) + C (2 * b ^ 2) * X ^ (2 * n) - C (b ^ 2) * X ^ (2 * n + 1)
    - C (2 * b) * X ^ (3 * n - 1) + C (2 * b) * X ^ (3 * n)
    - X ^ (4 * n - 1) + X ^ (4 * n)

theorem main : ∀ (p : ℕ), 0 < p → ∀ (k : Type) [Field k] [CharP k p] (n : ℕ), 2 < n →
    ∀ b : k, b ≠ 0 → b ≠ 1 → b ≠ -1 → ¬ IsSquare (polyF n b) := by
  sorry

end OMA.S_mo_245085
