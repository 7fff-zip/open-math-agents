import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R2_H3_R2
import Mathlib

-- Step Erdos396.erdos_396.R1.H2.R1.H2.R3.H2.R2.H3.R2.H1: hypothesis H1 of reduction Erdos396.erdos_396.R1.H2.R1.H2.R3.H2.R2.H3.R2
-- Credit: @weed1231
-- The falling factorial is a product over range (k + 1); a prime dividing a product divides a factor.

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R2_H3_R2.H1 := by
  intro n k p hp hdvd
  rw [Nat.descFactorial_eq_prod_range] at hdvd
  obtain ⟨i, hir, hpi⟩ := (Prime.dvd_finsetProd_iff hp.prime _).mp hdvd
  exact ⟨i, Nat.lt_succ_iff.mp (Finset.mem_range.mp hir), hpi⟩
