import OMAReductions.R_Erdos396_erdos_396_R5_H3_R1
import Mathlib

-- The original proof is credited to @futurum-dev.
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R5_H3_R1.H1 := by
  intro n k p hp _
  simp only [Nat.descFactorial_eq_prod_range, Prime.dvd_finset_prod_iff hp.prime,
    Finset.mem_range, Nat.lt_succ_iff]
