import OMAReductions.R_ZagierMZV_zagier_conjecture_R1

/-!
# Zagier's conjecture, weights ≥ 2: split off weight 2

H1 is weight 2: the only admissible index of weight 2 is `(2)`, so the span is `ℚ · ζ(2)`,
which is one-dimensional because `ζ(2) ≠ 0`.
H2 is the open regime of weights ≥ 3.
-/

-- Credit: @dogaozden

namespace OMA.R_ZagierMZV_zagier_conjecture_R1_H3_R1

/-- Weight 2. -/
def H1 : Prop := Module.finrank ℚ (ZagierMZV.mzvSpanOfWeight 2) = ZagierMZV.zagierDim 2

/-- The open regime: all weights ≥ 3. -/
def H2 : Prop := ∀ n : ℕ, 3 ≤ n →
  Module.finrank ℚ (ZagierMZV.mzvSpanOfWeight n) = ZagierMZV.zagierDim n

theorem main : H1 → H2 → OMA.R_ZagierMZV_zagier_conjecture_R1.H3 := by
  intro h1 h2 n hn
  rcases Nat.lt_or_ge n 3 with h | h
  · obtain rfl : n = 2 := by omega
    exact h1
  · exact h2 n h

end OMA.R_ZagierMZV_zagier_conjecture_R1_H3_R1
