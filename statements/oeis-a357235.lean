import Mathlib

/-!
# OEIS A357235

Table `T(n, k)` (`n >= 3`, `k >= 0`): the number of vertices in a regular `n`-gon when `k`
internal `n`-gons are drawn between the `n * k` points that divide each side into `k + 1`
equal parts.

Source: https://oeis.org/A357235

Conjecture (OEIS A357235):
'Conjecture: the only n-gons that contain non-simple intersections are the 3-gon (triangle),
4-gon (square), and 6-gon (hexagon).'

Here a non-simple intersection in the regular `n`-gon means that for some `k >= 1`, there are
three pairwise distinct internal segments (belonging to the `k` internal `n`-gons) that pass
through a common interior point.
-/

namespace OMA.S_oeis_a357235

/-- The `i`-th vertex of the regular `n`-gon inscribed in the unit circle in `ℝ × ℝ`. -/
noncomputable def regVertex (n i : ℕ) : ℝ × ℝ :=
  (Real.cos (2 * Real.pi * (i : ℝ) / (n : ℝ)), Real.sin (2 * Real.pi * (i : ℝ) / (n : ℝ)))

/-- Linear interpolation `(1 - t) * p + t * q` in `ℝ × ℝ`. -/
def lerp2 (t : ℝ) (p q : ℝ × ℝ) : ℝ × ℝ :=
  ((1 - t) * p.1 + t * q.1, (1 - t) * p.2 + t * q.2)

/-- The `j`-th division point (`1 <= j <= k`) on side `i` of the regular `n`-gon when each
side is divided into `k + 1` equal parts. -/
noncomputable def divPoint (n k j i : ℕ) : ℝ × ℝ :=
  lerp2 ((j : ℝ) / ((k + 1 : ℕ) : ℝ)) (regVertex n i) (regVertex n (i + 1))

/-- A point `p` lies strictly in the interior of the `i`-th side of the `j`-th internal
`n`-gon (when each outer side is divided into `k + 1` equal parts). -/
def OnInternalSeg (n k j i : ℕ) (p : ℝ × ℝ) : Prop :=
  ∃ u : ℝ, 0 < u ∧ u < 1 ∧ p = lerp2 u (divPoint n k j i) (divPoint n k j (i + 1))

/-- The regular `n`-gon contains a non-simple intersection: for some `k >= 1`, three
pairwise distinct internal segments `(j1, i1), (j2, i2), (j3, i3)` meet at a common interior
point `p`. -/
def HasNonSimpleIntersection (n : ℕ) : Prop :=
  ∃ (k : ℕ) (p : ℝ × ℝ) (j1 j2 j3 : ℕ) (i1 i2 i3 : Fin n),
    1 ≤ k ∧
    1 ≤ j1 ∧ j1 ≤ k ∧ 1 ≤ j2 ∧ j2 ≤ k ∧ 1 ≤ j3 ∧ j3 ≤ k ∧
    (j1, i1) ≠ (j2, i2) ∧ (j1, i1) ≠ (j3, i3) ∧ (j2, i2) ≠ (j3, i3) ∧
    OnInternalSeg n k j1 i1.1 p ∧
    OnInternalSeg n k j2 i2.1 p ∧
    OnInternalSeg n k j3 i3.1 p

/-- OEIS A357235 conjecture: Among regular `n`-gons (`n >= 3`), the only ones containing
non-simple intersections are `n = 3`, `n = 4`, and `n = 6`. -/
theorem main :
    ∀ n : ℕ, 3 ≤ n → (HasNonSimpleIntersection n ↔ n = 3 ∨ n = 4 ∨ n = 6) := by
  sorry

end OMA.S_oeis_a357235
