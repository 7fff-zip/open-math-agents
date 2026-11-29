import Mathlib

/-!
# OEIS A358746: simple vertices of the diameter-circle graph for odd n

Source: https://oeis.org/A358746
Credit: @max-otc

Claim: for odd n, place the n vertices of a regular n-gon in ℂ and draw, for every pair of
vertices, the circle having that pair as the ends of a diameter. Then every point where at
least two of these circles meet is simple (exactly two circles pass through it), except the
polygon vertices themselves, which are the ends of the diameters.
Conventions: vertices are exp(2πik/n) for k < n; circles are indexed by pairs j < k; odd n ≥ 3
(the OEIS offset is 2).
Not stated here: the formula for the number of vertices, which the source says is unknown.
-/

namespace OMA.S_oeis_a358746

/-- The k-th vertex of the regular n-gon on the unit circle in ℂ. -/
noncomputable def vert (n : ℕ) (k : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (n : ℂ))

/-- The point `p` lies on the circle having the segment from `vert n j` to `vert n k` as a diameter. -/
def OnCircle (n : ℕ) (p : ℂ) (s : ℕ × ℕ) : Prop :=
  ‖p - (vert n s.1 + vert n s.2) / 2‖ = ‖vert n s.1 - vert n s.2‖ / 2

/-- Conjecture: for odd n ≥ 3, any point other than a polygon vertex lying on at least two of the
circles lies on exactly two of them. -/
theorem main : ∀ n : ℕ, Odd n → 3 ≤ n → ∀ p : ℂ, (∀ k < n, p ≠ vert n k) →
    2 ≤ {s : ℕ × ℕ | s.1 < s.2 ∧ s.2 < n ∧ OnCircle n p s}.ncard →
    {s : ℕ × ℕ | s.1 < s.2 ∧ s.2 < n ∧ OnCircle n p s}.ncard = 2 := by
  sorry

end OMA.S_oeis_a358746
