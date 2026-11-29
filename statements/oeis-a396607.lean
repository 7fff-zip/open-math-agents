import Mathlib.Data.Int.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Order.Bounds.Basic

/-!
# A396607: Every nonnegative integer occurs in the binary spiral with no diagonal pair of 1-bits

Source: https://oeis.org/A396607 (Scott R. Shannon)
Credit: @Alienchisel

Write the initial zero as a single 0-bit. Write the following terms in
ordinary binary, most significant bit first, one bit per cell along a
square spiral. Each next term is the least unused positive integer for
which no two 1-cells are diagonally adjacent. This rule includes a
provisional 1 in the cell immediately after the term for the leading bit
of the next term.
-/

namespace OMA.S_oeis_a396607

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

def DiagonallyAdjacent (u v : ℤ × ℤ) : Prop :=
  let dx := (u.1 - v.1).natAbs
  let dy := (u.2 - v.2).natAbs
  dx = 1 ∧ dy = 1

/-- The number of bits in the ordinary binary expansion, including one bit for zero. -/
def bitLength (v : ℕ) : ℕ := v.log2 + 1

/-- The cell index at which the binary representation of term n starts. -/
def bitOffset (a : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => bitOffset a n + bitLength (a n)

/-- Cell i receives a 1 when v is written starting at cell s. -/
def OneAt (s v i : ℕ) : Prop :=
  ∃ k : ℕ, k < bitLength v ∧ i = s + k ∧
    v.testBit (bitLength v - 1 - k) = true

def Eligible (a : ℕ → ℕ) (n v : ℕ) : Prop :=
  let start := bitOffset a n
  let ones : Set ℕ := {i |
    (∃ j : ℕ, j < n ∧ OneAt (bitOffset a j) (a j) i) ∨
      OneAt start v i ∨ i = start + bitLength v}
  0 < v ∧ (∀ j < n, a j ≠ v) ∧
    ∀ i ∈ ones, ∀ j ∈ ones, ¬ DiagonallyAdjacent (position i) (position j)

theorem main :
    ∃ a : ℕ → ℕ, a 0 = 0 ∧
      (∀ n : ℕ, 0 < n → IsLeast {v : ℕ | Eligible a n v} (a n)) ∧
      ∀ v : ℕ, ∃ n : ℕ, a n = v := by
  sorry

end OMA.S_oeis_a396607
