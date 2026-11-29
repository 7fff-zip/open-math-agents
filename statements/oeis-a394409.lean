import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Order.Bounds.Basic

/-!
# A394409: Every integer greater than one occurs in the alternating greedy triangle

Source: https://oeis.org/A394409 (Scott R. Shannon)
Neighbor convention: https://oeis.org/A397219
Credit: @Alienchisel

Rows and columns are indexed from zero, and column numbers increase from
left to right. The top cell contains 2. Fill odd-numbered rows left to right
and even-numbered rows right to left. Each cell takes the least unused
positive integer sharing a nontrivial factor with each already filled
neighbor in its own row or directly above it.
-/

namespace OMA.S_oeis_a394409

/-- Cell (s, d) precedes cell (r, c) in the alternating traversal. -/
def Earlier (r c s d : ℕ) : Prop :=
  s < r ∨ (s = r ∧ (if r % 2 = 1 then d < c else c < d))

/-- The two possible upper neighbors and the two possible side neighbors. -/
def UpperOrSideNeighbor (r c s d : ℕ) : Prop :=
  (s + 1 = r ∧ (d = c ∨ d + 1 = c)) ∨
    (s = r ∧ (d + 1 = c ∨ c + 1 = d))

def Eligible (a : ℕ → ℕ → ℕ) (r c v : ℕ) : Prop :=
  0 < v ∧ (∀ s d : ℕ, d ≤ s → Earlier r c s d → a s d ≠ v) ∧
    ∀ s d : ℕ, d ≤ s → Earlier r c s d → UpperOrSideNeighbor r c s d →
      1 < Nat.gcd v (a s d)

theorem main :
    ∃ a : ℕ → ℕ → ℕ, a 0 0 = 2 ∧
      (∀ r c : ℕ, 0 < r → c ≤ r → IsLeast {v : ℕ | Eligible a r c v} (a r c)) ∧
      ∀ v : ℕ, 1 < v → ∃ r c : ℕ, c ≤ r ∧ a r c = v := by
  sorry

end OMA.S_oeis_a394409
