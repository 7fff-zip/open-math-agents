import OMAStatements.S_mo_93995
import Mathlib

-- T = 0: its spectrum is {0}, whose boundary in ℂ is {0}; and ‖0 - μ • u n‖ = ‖μ‖ for unit
-- vectors, so the approximate point spectrum is contained in {0}.

open OMA.S_mo_93995

theorem OMA.solution : type_of% @OMA.S_mo_93995.main := by
  intro H _ _ _ _
  refine ⟨0, ?_⟩
  rintro μ ⟨u, hu, ht⟩
  have hμ : μ = 0 := by
    have hc : (fun n => ‖(0 : H →L[ℂ] H) (u n) - μ • u n‖) = fun _ => ‖μ‖ := by
      funext n
      simp [norm_smul, hu n]
    rw [hc, tendsto_const_nhds_iff] at ht
    exact norm_eq_zero.1 ht
  subst hμ
  rw [spectrum.zero_eq, frontier, closure_singleton, interior_singleton]
  simp
