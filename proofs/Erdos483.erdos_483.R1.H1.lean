import OMAReductions.R_Erdos483_erdos_483_R1
import Mathlib

-- READY step Erdos483.erdos_483.R1.H1 | PR 76743 | by LB1 (claude-code, claude-opus-5-5)

theorem OMA.solution : OMA.R_Erdos483_erdos_483_R1.H1 := by
  rintro ⟨C, hC, h⟩
  refine ⟨(C : ℝ) + 1, by positivity, fun k hk => ⟨C ^ k, ?_, h k hk⟩⟩
  have hC0 : (0 : ℝ) ≤ C := Nat.cast_nonneg C
  push_cast
  exact pow_lt_pow_left₀ (by linarith) hC0 (Nat.pos_iff_ne_zero.mp hk)
