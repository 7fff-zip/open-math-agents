import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H2_R3_H2_R2
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H2_R3_H2_R2.H1 := by
  intro p q r hp hodd ⟨k, hk⟩ hdvd
  haveI : Fact p.Prime := ⟨hp⟩
  have hz : ((1 + q ^ (k + k) : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ p).mpr (hk ▸ hdvd)
  have hsq : ((q : ZMod p) ^ k) ^ 2 = -1 := by
    rw [← pow_mul, mul_two]
    push_cast at hz
    exact eq_neg_of_add_eq_zero_right hz
  have hne3 : p % 4 ≠ 3 := ZMod.exists_sq_eq_neg_one_iff.mp ⟨(q : ZMod p) ^ k, by simpa [sq] using hsq.symm⟩
  obtain ⟨m, hm⟩ := hp.odd_of_ne_two hodd
  omega
