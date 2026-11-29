import Mathlib.Data.Int.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Order.Bounds.Basic

/-!
# A255999: Every prime occurs in the greedy clockwise spiral

Source: https://oeis.org/A255999 (Vladimir Shevelev and Peter J. C. Moses)
Spiral definition: https://oeis.org/A253279
Credit: @Alienchisel

The spiral starts at the origin and proceeds east, south, west, and north.
The center and its four axial neighbors are filled before the greedy steps.
Each remaining cell takes the least unused positive integer sharing a
nontrivial factor with every already filled axial neighbor.
-/

namespace OMA.S_oeis_a255999

/-- The next lattice point on the clockwise square spiral. -/
def nextPosition (x y : ℤ) : ℤ × ℤ :=
  if 0 < x ∧ -x < y ∧ y < x then (x, y - 1)
  else if y < 0 ∧ y < x ∧ x ≤ -y then (x - 1, y)
  else if x < 0 ∧ x ≤ y ∧ y < -x then (x, y + 1)
  else (x + 1, y)

/-- The spiral position at a zero-based index. -/
def position : ℕ → ℤ × ℤ
  | 0 => (0, 0)
  | n + 1 =>
    let (x, y) := position n
    nextPosition x y

/-- The indices of the center and the four prefilled axial neighbors. -/
def IsSeed (n : ℕ) : Prop :=
  n = 0 ∨ n = 1 ∨ n = 3 ∨ n = 5 ∨ n = 7

/-- Two positions are adjacent if their lattice distance is one. -/
def Adjacent (u v : ℤ × ℤ) : Prop :=
  (u.1 - v.1).natAbs + (u.2 - v.2).natAbs = 1

/-- A candidate exceeds the five prefilled values, is unused, and shares the required factors. -/
def Eligible (a : ℕ → ℕ) (n b : ℕ) : Prop :=
  5 < b ∧ (∀ j < n, a j ≠ b) ∧
    ∀ j : ℕ, (j < n ∨ IsSeed j) → Adjacent (position j) (position n) →
      1 < Nat.gcd b (a j)

theorem main :
    ∃ a : ℕ → ℕ, a 0 = 1 ∧ a 1 = 2 ∧ a 3 = 3 ∧ a 5 = 4 ∧ a 7 = 5 ∧
      (∀ n : ℕ, ¬ IsSeed n → IsLeast {b : ℕ | Eligible a n b} (a n)) ∧
      ∀ p : ℕ, p.Prime → ∃ n : ℕ, a n = p := by
  sorry

end OMA.S_oeis_a255999
