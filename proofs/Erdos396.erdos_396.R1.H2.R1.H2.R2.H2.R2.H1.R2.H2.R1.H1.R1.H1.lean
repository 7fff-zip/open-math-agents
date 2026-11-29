import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R2_H1_R2_H2_R1_H1_R1
import Mathlib

-- Step Erdos396.erdos_396.R1.H2.R1.H2.R2.H2.R2.H1.R2.H2.R1.H1.R1.H1: hypothesis H1 of reduction Erdos396.erdos_396.R1.H2.R1.H2.R2.H2.R2.H1.R2.H2.R1.H1.R1
-- Credit: @weed1231
-- Kummer (Nat.factorization_choose): a carry at position j gives a positive valuation.

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R2_H1_R2_H2_R1_H1_R1.H1 := by
  intro m p j hp hj hc
  have hm := Nat.mod_le m (p ^ j)
  have hjl : j ≤ Nat.log p (m + m) := Nat.le_log_of_pow_le hp.one_lt (by omega)
  have hfac : m.centralBinom.factorization p =
      ((Finset.Ico 1 (Nat.log p (m + m) + 1)).filter
        fun i => p ^ i ≤ m % p ^ i + m % p ^ i).card := by
    rw [Nat.centralBinom_eq_two_mul_choose, two_mul]
    exact Nat.factorization_choose' hp (Nat.lt_succ_self _)
  have hpos : 0 < m.centralBinom.factorization p := by
    rw [hfac]
    apply Finset.card_pos.mpr
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hj, by omega⟩, by omega⟩⟩
  exact Nat.dvd_of_factorization_pos (Nat.ne_of_gt hpos)
