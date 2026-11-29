import Mathlib

/-!
# OEIS A117351: The prime-row, composite-column array is a permutation

Sources: https://oeis.org/A117351 and https://oeis.org/A082224

The indices are zero-based. Cells are visited on successive antidiagonals,
with the direction of traversal alternating. All entries use the least
unused positive value satisfying the required partial-sum conditions.
-/

namespace OMA.S_oeis_a117351

def position (r c : ℕ) : ℕ :=
  let s := r + c
  s * (s + 1) / 2 + (if s % 2 = 0 then c else r)

def Eligible (A : ℕ → ℕ → ℕ) (r c m : ℕ) : Prop :=
  let rowSum := (Finset.range c).sum (A r) + m
  let colSum := (Finset.range r).sum (fun i => A i c) + m
  0 < m ∧ (∀ i j, position i j < position r c → A i j ≠ m) ∧
    (0 < c → rowSum.Prime) ∧
    (0 < r → 2 ≤ colSum ∧ ¬ colSum.Prime)

theorem main :
    ∃ A : ℕ → ℕ → ℕ,
      (∀ r c, IsLeast {m | Eligible A r c m} (A r c)) ∧
      ∀ m : ℕ, 0 < m → ∃! cell : ℕ × ℕ, A cell.1 cell.2 = m := by
  sorry

end OMA.S_oeis_a117351
