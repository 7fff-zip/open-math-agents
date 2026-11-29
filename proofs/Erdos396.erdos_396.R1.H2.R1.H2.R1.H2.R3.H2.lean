import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R3

-- Step Erdos396.erdos_396.R1.H2.R1.H2.R1.H2.R3.H2: hypothesis H2 of reduction Erdos396.erdos_396.R1.H2.R1.H2.R1.H2.R3
-- Shorter proof (the first solve keeps its credit). Credit: @harrisonsmoove
-- Each term (2 n) / p^j - 2 (n / p^j) equals (2 (n mod p^j)) / p^j, which is at most 1 and is 0 unless p^j <= 2 (n mod p^j); so the sum is at most the number of such j (Finset.card_filter, Finset.sum_le_sum).

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R3.H2 := by
  intro p n hp
  rw [Finset.card_filter]
  refine Finset.sum_le_sum fun j _ => ?_
  have hq := pow_pos hp.pos j
  have h : 2 * n / p ^ j = 2 * (n % p ^ j) / p ^ j + 2 * (n / p ^ j) := by
    rw [← Nat.add_mul_div_left _ _ hq]; congr 1; linarith [Nat.div_add_mod n (p ^ j)]
  have := Nat.mod_lt n hq
  split_ifs with h'
  · have := Nat.div_lt_of_lt_mul (by linarith : 2 * (n % p ^ j) < p ^ j * 2)
    omega
  · rw [Nat.div_eq_of_lt (show 2 * (n % p ^ j) < p ^ j by omega)] at h
    omega
