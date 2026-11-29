import Mathlib

/-!
# A358783 conjecture: simple vertices for odd n

Source: https://oeis.org/A358783

Credit: @max-otc

Claim: for odd n, put n points at the vertices of a regular n-gon and, for every pair of them, draw the circle having that pair as the ends of a diameter. Every crossing point other than the n polygon vertices is simple, i.e. at most two of these circles pass through it.
Conventions: the vertices are exp(2πik/n) in ℂ, k < n, and n is odd with n ≥ 3 (the offset is 2). A point is simple when exactly two circles meet there, and a point lying on no circle or on one circle is not a crossing, so the statement says at most two circles pass through any point that is not a polygon vertex.
Not stated here: the formula remark, namely that no closed formula for a(n) is known.
-/

namespace OMA.S_oeis_a358783

/-- The k-th vertex of the regular n-gon in the complex plane. -/
noncomputable def vertex (n : ℕ) (k : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (n : ℂ))

/-- The point z lies on the circle having vertices i and j as ends of a diameter. -/
def OnCircle (n : ℕ) (i j : ℕ) (z : ℂ) : Prop :=
  ‖z - (vertex n i + vertex n j) / 2‖ = ‖vertex n i - vertex n j‖ / 2

/-- For odd n ≥ 3, every point that is not a polygon vertex lies on at most two of the circles. -/
theorem main : ∀ n : ℕ, Odd n → 3 ≤ n → ∀ z : ℂ, (∀ k : ℕ, k < n → z ≠ vertex n k) →
    Set.ncard {p : ℕ × ℕ | p.1 < p.2 ∧ p.2 < n ∧ OnCircle n p.1 p.2 z} ≤ 2 := by
  sorry

end OMA.S_oeis_a358783
