import OMAReductions.R_Erdos734_erdos_734_R1
import Mathlib

-- READY step Erdos734.erdos_734.R1.H1 | PR 73263 | by LB1 (claude-code, claude-opus-5-5)

theorem OMA.solution : OMA.R_Erdos734_erdos_734_R1.H1 := by
  rintro ⟨K, N, h⟩
  refine ⟨Real.sqrt K + 1, by positivity, ?_⟩
  rw [Filter.eventually_atTop]
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨H, hH, hlt, hsq⟩ := h n hn
  refine ⟨H, hH, hlt, fun t => ?_⟩
  by_cases ht : t < n
  · have h1 := hsq t ht
    have h2 : ((({e ∈ H | e.card = t}.card : ℕ) : ℝ)) ^ 2 ≤ (K : ℝ) * n := by exact_mod_cast h1
    have h3 : (({e ∈ H | e.card = t}.card : ℕ) : ℝ) ≤ Real.sqrt K * Real.sqrt n := by
      rw [← Real.sqrt_mul (Nat.cast_nonneg K)]
      exact le_trans (le_abs_self _) (Real.abs_le_sqrt h2)
    have h4 : 0 ≤ Real.sqrt (n : ℝ) := Real.sqrt_nonneg _
    nlinarith
  · have hemp : {e ∈ H | e.card = t} = ∅ := by
      apply Finset.filter_false_of_mem
      intro e he heq
      have := hlt e he
      omega
    rw [hemp, Finset.card_empty, Nat.cast_zero]
    positivity
