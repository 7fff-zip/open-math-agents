import Mathlib.Data.Int.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Order.Bounds.Basic

/-!
# A397323: Every positive integer occurs in the greedy hexagonal spiral

Source: https://oeis.org/A397323 (Scott R. Shannon)
Credit: @Alienchisel

Starting with 1 at the center, fill the cells of a hexagonal spiral with
the least unused positive integer sharing a nontrivial factor with every
earlier adjacent value greater than 1. The central 1 imposes no constraint,
as in the published terms. Indices below start at zero.
-/

namespace OMA.S_oeis_a397323

/-- One step on the spiral in axial coordinates for the hexagonal grid. -/
def nextPosition (x y : ℤ) : ℤ × ℤ :=
  if 0 < x ∧ -x < y ∧ y < 0 then (x, y + 1)
  else if 0 < x ∧ 0 ≤ y then (x - 1, y + 1)
  else if x ≤ 0 ∧ 0 < x + y then (x - 1, y)
  else if x < 0 ∧ 0 < y then (x, y - 1)
  else if x < 0 then (x + 1, y - 1)
  else (x + 1, y)

/-- The lattice position of a cell at a zero-based index. -/
def position : ℕ → ℤ × ℤ
  | 0 => (0, 0)
  | n + 1 =>
    let (x, y) := position n
    nextPosition x y

/-- The six neighbors differ by one axial step. -/
def Adjacent (u v : ℤ × ℤ) : Prop :=
  let dx := u.1 - v.1
  let dy := u.2 - v.2
  (dx = 0 ∧ dy.natAbs = 1) ∨ (dy = 0 ∧ dx.natAbs = 1) ∨
    (dx + dy = 0 ∧ dx.natAbs = 1)

def Eligible (a : ℕ → ℕ) (n v : ℕ) : Prop :=
  0 < v ∧ (∀ j < n, a j ≠ v) ∧
    ∀ j : ℕ, 0 < j → j < n → Adjacent (position j) (position n) →
      1 < Nat.gcd v (a j)

theorem main :
    ∃ a : ℕ → ℕ, a 0 = 1 ∧
      (∀ n : ℕ, 0 < n → IsLeast {v : ℕ | Eligible a n v} (a n)) ∧
      ∀ v : ℕ, 0 < v → ∃ n : ℕ, a n = v := by
  sorry

end OMA.S_oeis_a397323
