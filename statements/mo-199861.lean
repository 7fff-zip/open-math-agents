import Mathlib

/-!
# Langton's ant covers every n by 6 gridded torus

Source: https://mathoverflow.net/questions/199861
Credit: Sudharsan Rajendiran

Langton's ant moves on the `n × 6` gridded torus, all of whose cells are initially white: at each
step, on a white cell it turns 90 degrees right, on a black cell 90 degrees left, then it flips
the color of the cell and moves forward one cell. The ant enters a cycle before covering the
`n × 2` torus (`n ≥ 3`) and the `n × 4` torus (`n ≥ 5`); for the `n × 6` torus covering was checked
for `n ∈ [5, 60]` (in both orientations), and the question asks whether the ant covers (visits every
cell of) the `n × 6` torus for every `n ≥ 5`.

Conventions: cells are `ZMod n × ZMod 6`, colors `Bool` (`true` = black), the direction is a unit
vector `(a, b) : ℤ × ℤ`; turning right sends `(a, b)` to `(b, -a)` and turning left sends it to
`(-b, a)`. The ant starts at `(0, 0)`; we claim coverage for each of the four initial directions
(this covers both orientations `n × 6` and `6 × n` of the question's data; the starting cell is
irrelevant by translation, and the turning convention by reflection).
-/

namespace OMA.S_mo_199861

/-- The state of the system: colors of the cells, position and direction of the ant. -/
structure St (n : ℕ) where
  black : ZMod n × ZMod 6 → Bool
  pos : ZMod n × ZMod 6
  dir : ℤ × ℤ

/-- One step of Langton's ant: turn right on white, left on black, flip the cell, move forward. -/
def step {n : ℕ} (s : St n) : St n :=
  let d : ℤ × ℤ := if s.black s.pos then (-s.dir.2, s.dir.1) else (s.dir.2, -s.dir.1)
  { black := Function.update s.black s.pos (!s.black s.pos)
    pos := s.pos + ((d.1 : ZMod n), (d.2 : ZMod 6))
    dir := d }

/-- The state after `t` steps, starting on the all-white torus at `(0, 0)` with direction `d`. -/
def st (n : ℕ) (d : ℤ × ℤ) (t : ℕ) : St n :=
  step^[t] { black := fun _ => false, pos := 0, dir := d }

theorem main :
    ∀ n : ℕ, 5 ≤ n → ∀ d ∈ ({(1, 0), (0, 1), (-1, 0), (0, -1)} : Set (ℤ × ℤ)),
      ∀ c : ZMod n × ZMod 6, ∃ t : ℕ, (st n d t).pos = c := by
  sorry

end OMA.S_mo_199861
