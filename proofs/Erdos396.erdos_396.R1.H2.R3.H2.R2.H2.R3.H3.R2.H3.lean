import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R3_H3_R2
import Mathlib

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R3_H3_R2.H3 := by
  intro n p L hp hn hdvd j hj
  obtain ⟨hj1, hjL⟩ := Finset.mem_Icc.mp hj
  have hpj_dvd : p ^ j ∣ n + 1 := (pow_dvd_pow p hjL).trans hdvd
  obtain ⟨q, hq⟩ := hpj_dvd
  have hq1 : 1 ≤ q := by
    rcases q with _ | q
    · simp at hq
    · omega
  have hpj2 : 2 ≤ p ^ j := by
    have h1 : 2 ^ 1 ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) hj1
    have h2 : 2 ^ j ≤ p ^ j := Nat.pow_le_pow_left hp.two_le j
    omega
  have hn_eq : n = (p ^ j - 1) + p ^ j * (q - 1) := by
    have hmul : p ^ j * q = p ^ j + p ^ j * (q - 1) := by
      calc p ^ j * q = p ^ j * (1 + (q - 1)) := by congr 1; omega
        _ = p ^ j + p ^ j * (q - 1) := by ring
    omega
  have hmod : n % p ^ j = p ^ j - 1 := by
    rw [hn_eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  omega
