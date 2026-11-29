import Mathlib

/-!
# OEIS A292764: Minimum moves in four-peg cyclic Hanoi

Source: https://oeis.org/A292764

A disk may move only to the next peg around the cycle. Smaller disks
block it on its current peg or its destination. The full stack moves
from peg 0 to peg 2. Disk indices are in increasing size order.
-/

namespace OMA.S_oeis_a292764

def Move {n : ℕ} (a b : Fin n → Fin 4) : Prop :=
  ∃ disk : Fin n, b disk = a disk + 1 ∧
    (∀ other, other ≠ disk → b other = a other) ∧
    ∀ other < disk, a other ≠ a disk ∧ a other ≠ b disk

def CanTransfer (n moves : ℕ) : Prop :=
  ∃ path : Fin (moves + 1) → Fin n → Fin 4,
    path 0 = (fun _ => 0) ∧ path (Fin.last moves) = (fun _ => 2) ∧
    ∀ i : Fin moves, Move (path i.castSucc) (path i.succ)

theorem main :
    ∃ a : ℕ → ℕ, (∀ n, IsLeast {moves | CanTransfer n moves} (a n)) ∧
      (∀ n ≥ 9, a n = a (n - 1) + 2 * a (n - 3) + (if Odd n then 18 else 14)) ∧
      (∀ n > 10, a n + 2 * a (n - 5) = a (n - 1) + a (n - 2) + a (n - 3)) ∧
      let X : PowerSeries ℚ := PowerSeries.X
      let A : PowerSeries ℚ := PowerSeries.mk (fun n => (a n : ℚ))
      (1 - X) * (1 + X) * (1 - X - 2 * X ^ 3) * A =
        2 * X * (1 + 3 * X + 4 * X ^ 2 + 4 * X ^ 3 + 2 * X ^ 4 +
          2 * X ^ 5 + 2 * X ^ 6 - 2 * X ^ 9) := by
  sorry

end OMA.S_oeis_a292764
