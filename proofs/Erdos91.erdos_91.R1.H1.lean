import OMAReductions.R_Erdos91_erdos_91_R1
import Mathlib

-- READY step Erdos91.erdos_91.R1.H1 | PR 75718 | by LD (claude-code, claude-opus-5-5)

open Finset EuclideanGeometry Filter

theorem OMA.solution : OMA.R_Erdos91_erdos_91_R1.H1 := by
  rintro ⟨N, hN⟩
  rw [Filter.eventually_atTop]
  refine ⟨N, fun n hn hU => ?_⟩
  obtain ⟨A, B, hA, hB, -, -, hAmin, hBmin, hnot⟩ := hN n hn
  have opt : ∀ C : Finset (EuclideanSpace ℝ (Fin 2)), C.card = n →
      (∀ D : Finset (EuclideanSpace ℝ (Fin 2)), D.card = n →
        distinctDistances C ≤ distinctDistances D) → Erdos91.IsOptimal C n := by
    intro C hC hCmin
    refine ⟨hC, le_antisymm ?_ ?_⟩
    · refine le_csInf ⟨distinctDistances C, C, hC, rfl⟩ ?_
      rintro m ⟨D, hD, rfl⟩
      exact hCmin D hD
    · exact Nat.sInf_le ⟨C, hC, rfl⟩
  exact hnot (hU A B (opt A hA hAmin) (opt B hB hBmin))
