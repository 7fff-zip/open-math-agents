import Mathlib.Data.Int.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Order.Bounds.Basic

/-!
# A257339: Every positive integer occurs in the coprime square spiral

Source: https://oeis.org/A257339 (N. J. A. Sloane)
Credit: @Alienchisel

Place 1 at the center of a clockwise square spiral. Each subsequent cell
takes the least unused positive integer coprime to every already filled
neighbor, including cells that touch only at a corner.
-/

namespace OMA.S_oeis_a257339

/-- The next lattice point on the clockwise square spiral. -/
def nextPosition (x y : ℤ) : ℤ × ℤ :=
  if 0 < x ∧ -x < y ∧ y < x then (x, y - 1)
  else if y < 0 ∧ y < x ∧ x ≤ -y then (x - 1, y)
  else if x < 0 ∧ x ≤ y ∧ y < -x then (x, y + 1)
  else (x + 1, y)

/-- The position of a cell at a zero-based index. -/
def position : ℕ → ℤ × ℤ
  | 0 => (0, 0)
  | n + 1 =>
    let (x, y) := position n
    nextPosition x y

/-- Two cells are neighbors if they share an edge or a corner. -/
def Adjacent (u v : ℤ × ℤ) : Prop :=
  max (u.1 - v.1).natAbs (u.2 - v.2).natAbs = 1

def Eligible (a : ℕ → ℕ) (n v : ℕ) : Prop :=
  0 < v ∧ (∀ j < n, a j ≠ v) ∧
    ∀ j < n, Adjacent (position j) (position n) → Nat.Coprime v (a j)

theorem main :
    ∃ a : ℕ → ℕ, a 0 = 1 ∧
      (∀ n : ℕ, 0 < n → IsLeast {v : ℕ | Eligible a n v} (a n)) ∧
      ∀ v : ℕ, 0 < v → ∃ n : ℕ, a n = v := by
  sorry

end OMA.S_oeis_a257339
