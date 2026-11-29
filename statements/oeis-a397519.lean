import Mathlib.Data.Nat.Dist
import Mathlib.Data.Nat.Log
import Mathlib.Order.Bounds.Basic

/-!
# A397519: Every nonnegative integer occurs in the binary plot with nonattacking zeros

Source: https://oeis.org/A397519 (Scott R. Shannon)
Credit: @Alienchisel

Each term forms one row of the plot. The rows are aligned at the
least significant bit, with no leading zeros. The number zero occupies
one cell. At each row choose the least unused number that creates no
pair of zero bits separated by a chess knight's move.
-/

namespace OMA.S_oeis_a397519

/-- Column zero is the least significant bit. Columns past the last bit are absent. -/
def ZeroBit (v column : ℕ) : Prop :=
  column ≤ v.log2 ∧ v.testBit column = false

def Eligible (a : ℕ → ℕ) (n v : ℕ) : Prop :=
  (∀ r < n, a r ≠ v) ∧
    ∀ r < n, ∀ i j : ℕ, ZeroBit (a r) i → ZeroBit v j →
      ¬ ((n = r + 1 ∧ Nat.dist i j = 2) ∨ (n = r + 2 ∧ Nat.dist i j = 1))

theorem main :
    ∃ a : ℕ → ℕ, (∀ n : ℕ, IsLeast {v : ℕ | Eligible a n v} (a n)) ∧
      Function.Surjective a := by
  sorry

end OMA.S_oeis_a397519
