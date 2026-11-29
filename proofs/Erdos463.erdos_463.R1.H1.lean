import OMAReductions.R_Erdos463_erdos_463_R1
import Mathlib

-- READY step Erdos463.erdos_463.R1.H1 | PR 76727 | by LB3 (claude-code, claude-opus-5-5)


open Filter

theorem OMA.solution : OMA.R_Erdos463_erdos_463_R1.H1 := by
  unfold OMA.R_Erdos463_erdos_463_R1.H1
  intro h
  choose N hN using h
  refine ⟨fun n => Nat.findGreatest (fun K => N K ≤ n) n, ?_, ?_⟩
  · rw [Filter.tendsto_atTop_atTop]
    intro b
    refine ⟨max (N b) b, fun n hn => ?_⟩
    exact Nat.le_findGreatest (le_trans (le_max_right _ _) hn) (le_trans (le_max_left _ _) hn)
  · rw [Filter.eventually_atTop]
    refine ⟨N 0, fun n hn => ?_⟩
    have hspec : N (Nat.findGreatest (fun K => N K ≤ n) n) ≤ n :=
      Nat.findGreatest_spec (P := fun K => N K ≤ n) (Nat.zero_le n) hn
    exact hN _ n hspec
