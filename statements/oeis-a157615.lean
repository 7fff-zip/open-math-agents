import Mathlib

/-!
# A157615: alternating self-avoiding paths on a square board

On an `n x n` board, `a(n)` is the maximal number of squares covered by a
self-avoiding path made of alternated vertical and horizontal unitary steps
(OEIS A157615).

David Wilson conjectures the formula `a(1) = 1`, then `a(n) = n^2 - n + 2`
for even `n` and `a(n) = n^2 - 2n + 4` for odd `n > 1`.

Reading of the definition: a path is a function `p : ℕ → ℕ × ℕ` whose first
`m` values are distinct cells of the `n x n` board (coordinates in
`{0, ..., n-1}`), consecutive values differ by a unit step, and any two
consecutive steps have different axes. The first step may be of either kind
and the path may start anywhere; the variant starting at a corner is A157616.
The eighteen listed terms of A157615 (n = 1..18) agree with the conjectured
formula, and the definition above reproduces the listed terms for n <= 5.

Source: https://oeis.org/A157615
Credit: @trnorga
-/

namespace OMA.S_oeis_a157615

/-- Cells of the board, as pairs of coordinates. -/
abbrev Cell := ℕ × ℕ

/-- Consecutive natural numbers. -/
def Step (x y : ℕ) : Prop := x + 1 = y ∨ y + 1 = x

/-- A unit vertical step. -/
def VStep (p q : Cell) : Prop := Step p.1 q.1 ∧ p.2 = q.2

/-- A unit horizontal step. -/
def HStep (p q : Cell) : Prop := Step p.2 q.2 ∧ p.1 = q.1

/-- The first `m` values of `p` are distinct cells of the `n x n` board,
consecutive values are joined by unit steps, and consecutive steps alternate
between the vertical and the horizontal axis. -/
def Covers (n m : ℕ) : Prop :=
  ∃ p : ℕ → Cell,
    (∀ i < m, (p i).1 < n ∧ (p i).2 < n) ∧
    (∀ i < m, ∀ j < m, p i = p j → i = j) ∧
    (∀ i, i + 1 < m → VStep (p i) (p (i + 1)) ∨ HStep (p i) (p (i + 1))) ∧
    (∀ i, i + 2 < m →
      (VStep (p i) (p (i + 1)) ∧ HStep (p (i + 1)) (p (i + 2))) ∨
      (HStep (p i) (p (i + 1)) ∧ VStep (p (i + 1)) (p (i + 2))))

/-- The lengths of alternating self-avoiding paths on the `n x n` board. -/
def lengths (n : ℕ) : Set ℕ := {m | Covers n m}

/-- Wilson's conjectured formula for A157615. -/
def wf (n : ℕ) : ℕ :=
  if n = 1 then 1 else if 2 ∣ n then n ^ 2 - n + 2 else n ^ 2 - 2 * n + 4

/-- A157615 agrees with Wilson's formula for every positive board size. -/
theorem main : ∀ n : ℕ, 1 ≤ n → IsGreatest (lengths n) (wf n) := by
  sorry

end OMA.S_oeis_a157615
