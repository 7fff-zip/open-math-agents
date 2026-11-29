import Mathlib

/-!
# Connected shadings hitting every 2×2 block of a 4n×4n grid

Source: https://mathoverflow.net/questions/224391
Credit: @petepp2

Partition a `4n × 4n` grid of unit squares into the `4n²` squares of side `2` with sides on grid
lines. What is the minimum number of unit squares that can be shaded so that every `2 × 2` square
contains a shaded square and the shaded squares are connected through edge-adjacent shaded squares?
The poser conjectures the answer `6n² - 2` (attained by a construction given in the source).

Unit squares are pairs `(i, j)` with `i, j < 4n`; the `2 × 2` square containing `(i, j)` is
indexed by `(i / 2, j / 2)`. Connectivity is connectivity of the subgraph of the grid graph on `ℕ²`
induced by the shaded squares.
-/

namespace OMA.S_mo_224391

/-- The grid graph on `ℕ × ℕ`: unit squares sharing a side are adjacent. -/
def grid : SimpleGraph (ℕ × ℕ) :=
  SimpleGraph.fromRel fun p q => (p.1 = q.1 ∧ p.2 + 1 = q.2) ∨ (p.2 = q.2 ∧ p.1 + 1 = q.1)

/-- `S` is an admissible shading of the `4n × 4n` grid: it lies in the grid, meets every `2 × 2`
block of the partition, and is connected. -/
def Admissible (n : ℕ) (S : Finset (ℕ × ℕ)) : Prop :=
  (∀ p ∈ S, p.1 < 4 * n ∧ p.2 < 4 * n) ∧
  (∀ i j, i < 2 * n → j < 2 * n → ∃ p ∈ S, p.1 / 2 = i ∧ p.2 / 2 = j) ∧
  (grid.induce (S : Set (ℕ × ℕ))).Connected

/-- MathOverflow 224391 (conjectured answer): the minimum size of an admissible shading of the
`4n × 4n` grid is `6n² - 2`. -/
theorem main : ∀ n : ℕ, 1 ≤ n →
    (∃ S, Admissible n S ∧ S.card = 6 * n ^ 2 - 2) ∧
    ∀ S, Admissible n S → 6 * n ^ 2 - 2 ≤ S.card := by
  sorry

end OMA.S_mo_224391
