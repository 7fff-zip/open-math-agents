import Mathlib

/-!
# OEIS A387890: Even perfect-power gap descents

Source: https://oeis.org/A387890

A gap is recorded only when its endpoints are consecutive among all perfect
powers and both endpoints have the indicated parity. A descent value is the
smaller gap in a decreasing pair of successive recorded gaps.
-/

namespace OMA.S_oeis_a387890

def PerfectPower (n : ℕ) : Prop :=
  ∃ b e : ℕ, 2 ≤ b ∧ 2 ≤ e ∧ n = b ^ e

def GapAt (start gap : ℕ) : Prop :=
  Even start ∧ Even (start + gap) ∧ 0 < gap ∧
    PerfectPower start ∧ PerfectPower (start + gap) ∧
    ∀ n : ℕ, start < n → n < start + gap → ¬ PerfectPower n

def DescentTo (gap : ℕ) : Prop :=
  ∃ start next previousGap : ℕ,
    start < next ∧ gap < previousGap ∧ GapAt start previousGap ∧ GapAt next gap ∧
      ∀ n : ℕ, start < n → n < next → ∀ g, ¬ GapAt n g

theorem main :
    IsLeast {gap | DescentTo gap} 8 := by
  sorry

end OMA.S_oeis_a387890
