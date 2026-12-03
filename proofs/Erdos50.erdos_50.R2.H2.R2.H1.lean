import OMAReductions.R_Erdos50_erdos_50_R2_H2_R2
import Mathlib

/-! The rationals in (0, 1) with reduced denominator at most 3 are 1/2, 1/3 and 2/3,
  the totient ratios at 2, 6 and 3. -/

theorem OMA.solution : OMA.R_Erdos50_erdos_50_R2_H2_R2.H1 := by
  intro q h0 h1 hd
  have h0' : (0 : ℚ) < q := by exact_mod_cast h0
  have h1' : q < 1 := by exact_mod_cast h1
  have hn0 : 0 < q.num := Rat.num_pos.mpr h0'
  have hn1 : q.num < q.den := by
    have := Rat.num_lt_denom_iff.mpr h1'
    exact_mod_cast this
  have hdpos := q.den_pos
  have hq : (q : ℝ) = (q.num : ℝ) / (q.den : ℝ) := by
    rw [Rat.cast_def]
  have t2 : Nat.totient 2 = 1 := by decide
  have t3 : Nat.totient 3 = 2 := by decide
  have t6 : Nat.totient 6 = 2 := by decide
  rcases (by omega : q.den = 1 ∨ q.den = 2 ∨ q.den = 3) with h | h | h
  · omega
  · have hn : q.num = 1 := by omega
    refine ⟨2, by norm_num, ?_⟩
    rw [hq, hn, h, t2]; norm_num
  · rcases (by omega : q.num = 1 ∨ q.num = 2) with hn | hn
    · refine ⟨6, by norm_num, ?_⟩
      rw [hq, hn, h, t6]; norm_num
    · refine ⟨3, by norm_num, ?_⟩
      rw [hq, hn, h, t3]; norm_num
