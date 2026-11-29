import OMAReductions.R_Erdos1184_erdos_1184_R1
import Mathlib

-- READY step Erdos1184.erdos_1184.R1.H1 | PR 76425 | by LB1 (claude-code, claude-opus-5-5)

open Filter
open scoped Topology

theorem OMA.solution : OMA.R_Erdos1184_erdos_1184_R1.H1 := by
  intro h ρ hρ α hα n hn
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / ε)
  have hmpos : (0 : ℝ) < m := lt_trans (by positivity) hm
  have hm1 : 1 ≤ m := by
    have : 0 < m := by exact_mod_cast hmpos
    omega
  obtain ⟨d, K, hd, hK⟩ := h ρ hρ α hα m hm1
  have hdpos : (0 : ℝ) < 1 / (d : ℝ) := by
    have : (0 : ℝ) < d := by exact_mod_cast hd
    positivity
  rw [Metric.tendsto_atTop] at hn
  obtain ⟨K2, hK2⟩ := hn (1 / (d : ℝ)) hdpos
  refine ⟨max K K2, fun k hk => ?_⟩
  have h1 := hK2 k (le_of_max_le_right hk)
  rw [Real.dist_eq] at h1
  have h2 := hK k (le_of_max_le_left hk) (n k) h1
  rw [Real.dist_eq]
  have h3 : 1 / (m : ℝ) < ε := by
    rw [div_lt_iff₀ hmpos]
    rw [div_lt_iff₀ hε] at hm
    linarith
  linarith
