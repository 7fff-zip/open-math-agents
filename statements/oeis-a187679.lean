import Mathlib

/-!
# A187679: connect the dots with straight line segments

Source: https://oeis.org/A187679
Credit: @max-otc

Claim: for n ≥ 3, the minimal number of straight line segments in a connected polyline (consecutive segments share endpoints, vertices arbitrary real points) passing through all points of the n X n grid {0..n-1}^2 is 2n-2.
Conventions: grid points are (i, j) with i, j < n, as real pairs. A polyline with k segments is given by k+1 vertices.
Not stated here: the conjecture a(7)=9 for circular arcs (arcs are not formalized), and the values a(1)=1, a(2)=3.
-/

namespace OMA.S_oeis_a187679

/-- There is a connected polyline with k segments whose union contains every point of the n X n grid. -/
def Coverable (n k : ℕ) : Prop :=
  ∃ p : Fin (k + 1) → ℝ × ℝ, ∀ i j : Fin n,
    ∃ t : Fin k, (((i : ℕ) : ℝ), ((j : ℕ) : ℝ)) ∈ segment ℝ (p t.castSucc) (p t.succ)

theorem main : ∀ n : ℕ, 3 ≤ n → IsLeast {k : ℕ | Coverable n k} (2 * n - 2) := by
  sorry

end OMA.S_oeis_a187679
