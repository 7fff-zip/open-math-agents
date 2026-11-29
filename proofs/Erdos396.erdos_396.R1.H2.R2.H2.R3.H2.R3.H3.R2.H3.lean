import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R3_H3_R2
import Mathlib

-- Step Erdos396.erdos_396.R1.H2.R2.H2.R3.H2.R3.H3.R2.H3: hypothesis H3 of reduction Erdos396.erdos_396.R1.H2.R2.H2.R3.H2.R3.H3.R2
-- Credit: @sarrazola
-- If p ^ L divides n + 1 and 1 ≤ j ≤ L, then p ^ j divides n + 1, so n % p ^ j = p ^ j - 1,
-- and p ^ j ≤ 2 * (p ^ j - 1) because p ^ j ≥ p ≥ 2.

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R3_H3_R2.H3 := by
  intro n p L hp hn hdvd j hj
  obtain ⟨hj1, hjL⟩ := Finset.mem_Icc.mp hj
  have hpj : p ^ j ∣ n + 1 := (pow_dvd_pow p hjL).trans hdvd
  have hp2 : 2 ≤ p := hp.two_le
  have hq2 : 2 ≤ p ^ j := le_trans hp2 (Nat.le_self_pow (by omega) p)
  obtain ⟨c, hc⟩ := hpj
  have hc1 : 1 ≤ c := by
    rcases Nat.eq_zero_or_pos c with h0 | h0
    · rw [h0, mul_zero] at hc; omega
    · exact h0
  have hmod : n % p ^ j = p ^ j - 1 := by
    have hn' : n = (p ^ j - 1) + p ^ j * (c - 1) := by
      obtain ⟨d, rfl⟩ : ∃ d, c = d + 1 := ⟨c - 1, by omega⟩
      rw [Nat.add_sub_cancel, Nat.mul_add, Nat.mul_one] at *
      omega
    rw [hn', Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  rw [hmod]
  omega
