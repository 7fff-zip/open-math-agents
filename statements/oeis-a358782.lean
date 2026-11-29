import Mathlib

/-!
# A358782 conjecture: odd n gives only simple crossing points besides the polygon vertices

Source: https://oeis.org/A358782
Credit: @max-otc

Claim: for odd n, every vertex of the circle arrangement other than the n polygon points (the diameter endpoints) is simple.
Conventions fixed: the polygon points are the n-th roots of unity in ℂ, and the circle for i < j has the segment from z_i to z_j as a diameter.
'Simple' is read as exactly two of these circles passing through the point. So the claim is that every point of ℂ that is not a polygon point lies on at most two of the circles. The range is odd n ≥ 3.
Not stated here: the remark that no formula is known.
-/

namespace OMA.S_oeis_a358782

/-- The i-th vertex of the regular n-gon, as an n-th root of unity. -/
noncomputable def z (n : ℕ) (k : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (n : ℂ))

/-- The point p lies on the circle having the segment from z i to z j as a diameter. -/
def OnCircle (n : ℕ) (i j : ℕ) (p : ℂ) : Prop :=
  ‖p - (z n i + z n j) / 2‖ = ‖z n i - z n j‖ / 2

theorem main : ∀ n : ℕ, Odd n → 3 ≤ n → ∀ p : ℂ, (∀ k : Fin n, p ≠ z n k) →
    Set.ncard {q : Fin n × Fin n | q.1 < q.2 ∧ OnCircle n q.1 q.2 p} ≤ 2 := by
  sorry

end OMA.S_oeis_a358782
