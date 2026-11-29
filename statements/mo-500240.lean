import Mathlib

/-!
# The most distant point pair and the smallest enclosing circle

Source: https://mathoverflow.net/questions/500240

Status: open question (MathOverflow, Manfred Weis, 2025-09-11)

The asker looks for a proof or a counterexample of the following conjecture: *among all pairs
of points from a finite set in the Euclidean plane that are at maximal distance, there exists
at least one pair with both points on the smallest enclosing circle of the point set.*

Conventions:
* Points are elements of `ℝ × ℝ`, and `edist2 p q` is their Euclidean distance
  `√((p₁ - q₁)² + (p₂ - q₂)²)` (written out, since the product metric on `ℝ × ℝ` in Mathlib
  is the sup metric).
* A circle with center `c` and radius `r` encloses `S` if every point of `S` is at distance
  at most `r` from `c`; it is a smallest enclosing circle if no enclosing circle has a smaller
  radius. A point lies on the circle if its distance to `c` is exactly `r`.
* A pair `p, q ∈ S` is at maximal distance if `edist2 x y ≤ edist2 p q` for all `x, y ∈ S`.
  The point set is any nonempty finite set (for a single point the only pair is `p = q`, and
  for two or more points a pair at maximal distance automatically has `p ≠ q`).
* `main` states the conjecture.
-/

namespace OMA.S_mo_500240

/-- The Euclidean distance between two points of the plane. -/
noncomputable def edist2 (p q : ℝ × ℝ) : ℝ :=
  Real.sqrt ((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2)

/-- The circle with center `c` and radius `r` encloses the point set `S`. -/
def Encloses (S : Finset (ℝ × ℝ)) (c : ℝ × ℝ) (r : ℝ) : Prop :=
  ∀ p ∈ S, edist2 p c ≤ r

/-- The circle with center `c` and radius `r` is a smallest enclosing circle of `S`. -/
def IsSmallestEnclosing (S : Finset (ℝ × ℝ)) (c : ℝ × ℝ) (r : ℝ) : Prop :=
  Encloses S c r ∧ ∀ (c' : ℝ × ℝ) (r' : ℝ), Encloses S c' r' → r ≤ r'

/-- The conjecture: some pair of points of `S` at maximal distance has both points on the
smallest enclosing circle. -/
theorem main : ∀ (S : Finset (ℝ × ℝ)), S.Nonempty →
    ∀ (c : ℝ × ℝ) (r : ℝ), IsSmallestEnclosing S c r →
      ∃ p ∈ S, ∃ q ∈ S, (∀ x ∈ S, ∀ y ∈ S, edist2 x y ≤ edist2 p q) ∧
        edist2 p c = r ∧ edist2 q c = r := by
  sorry

end OMA.S_mo_500240
