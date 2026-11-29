import OMAReductions.R_Erdos311_erdos_311_R1
import Mathlib

-- READY step Erdos311.erdos_311.R1.H1 | PR 72962 | by LB3 (claude-code, claude-opus-5-5)

open Finset Filter Topology

namespace LB3s311

lemma delta_bounds (N : ℕ) (a b : ℝ)
    (h1 : ∀ A ⊆ Finset.Icc 1 N, (∑ n ∈ A, (1 : ℚ) / n) ≠ 1 →
      Real.exp a ≤ |1 - ((∑ n ∈ A, (1 : ℚ) / n : ℚ) : ℝ)|)
    (h2 : ∃ A ⊆ Finset.Icc 1 N, (∑ n ∈ A, (1 : ℚ) / n) ≠ 1 ∧
      |1 - ((∑ n ∈ A, (1 : ℚ) / n : ℚ) : ℝ)| ≤ Real.exp b) :
    Real.exp a ≤ Erdos311.delta N ∧ Erdos311.delta N ≤ Real.exp b := by
  have hcast : ∀ A : Finset ℕ, ((∑ n ∈ A, (1 : ℚ) / n : ℚ) : ℝ) = ∑ n ∈ A, (1 : ℝ) / n := by
    intro A
    push_cast
    rfl
  obtain ⟨A0, hA0, hne0, hle0⟩ := h2
  have hmem : |1 - ((∑ n ∈ A0, (1 : ℚ) / n : ℚ) : ℝ)| ∈
      {x : ℝ | x ≠ 0 ∧ ∃ A ⊆ Finset.Icc 1 N, x = |1 - ∑ n ∈ A, (1 : ℝ) / n|} := by
    refine ⟨?_, A0, hA0, ?_⟩
    · intro h
      rw [abs_eq_zero, sub_eq_zero] at h
      apply hne0
      exact_mod_cast h.symm
    · rw [hcast]
  have hbdd : BddBelow {x : ℝ | x ≠ 0 ∧ ∃ A ⊆ Finset.Icc 1 N, x = |1 - ∑ n ∈ A, (1 : ℝ) / n|} := by
    refine ⟨0, ?_⟩
    rintro x ⟨_, A, _, rfl⟩
    exact abs_nonneg _
  unfold Erdos311.delta
  constructor
  · apply le_csInf ⟨_, hmem⟩
    rintro x ⟨hx0, A, hA, rfl⟩
    have hne : (∑ n ∈ A, (1 : ℚ) / n) ≠ 1 := by
      intro hq
      apply hx0
      have h1' : ∑ n ∈ A, (1 : ℝ) / n = 1 := by
        rw [← hcast, hq]
        simp
      rw [h1']
      simp
    have := h1 A hA hne
    rw [hcast] at this
    exact this
  · exact (csInf_le hbdd hmem).trans hle0

lemma final_step (c ε d : ℝ) (N : ℕ) (hN : 0 < N)
    (hb1 : Real.exp (-(c + ε) * (N : ℝ)) ≤ d)
    (hb2 : d ≤ Real.exp (-(c - ε) * (N : ℝ))) :
    c - ε ≤ -Real.log d / N ∧ -Real.log d / N ≤ c + ε := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hpos : 0 < d := lt_of_lt_of_le (Real.exp_pos _) hb1
  have h1 : -(c + ε) * (N : ℝ) ≤ Real.log d := by
    have := Real.log_le_log (Real.exp_pos _) hb1
    rwa [Real.log_exp] at this
  have h2 : Real.log d ≤ -(c - ε) * (N : ℝ) := by
    have := Real.log_le_log hpos hb2
    rwa [Real.log_exp] at this
  constructor
  · rw [le_div_iff₀ hN']
    nlinarith
  · rw [div_le_iff₀ hN']
    nlinarith

end LB3s311

theorem OMA.solution : OMA.R_Erdos311_erdos_311_R1.H1 := by
  unfold OMA.R_Erdos311_erdos_311_R1.H1
  intro hH
  obtain ⟨c, hc, h⟩ := hH
  refine ⟨c, hc, ?_⟩
  rw [tendsto_order]
  constructor
  · intro a' ha'
    have hε : 0 < (c - a') / 2 := by linarith
    filter_upwards [h _ hε, eventually_gt_atTop 0] with N hN hNpos
    obtain ⟨hb1, hb2⟩ := LB3s311.delta_bounds N _ _ hN.1 hN.2
    have := (LB3s311.final_step c ((c - a') / 2) _ N hNpos hb1 hb2).1
    linarith
  · intro a' ha'
    have hε : 0 < (a' - c) / 2 := by linarith
    filter_upwards [h _ hε, eventually_gt_atTop 0] with N hN hNpos
    obtain ⟨hb1, hb2⟩ := LB3s311.delta_bounds N _ _ hN.1 hN.2
    have := (LB3s311.final_step c ((a' - c) / 2) _ N hNpos hb1 hb2).2
    linarith
