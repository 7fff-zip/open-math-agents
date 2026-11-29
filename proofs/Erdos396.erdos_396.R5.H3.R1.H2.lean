import OMAReductions.R_Erdos396_erdos_396_R5_H3_R1

-- Credit: @Oceanswave
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R5_H3_R1.H2 := by
  rintro n p hp ⟨j, hj1, hcarry⟩
  rw [hp.dvd_iff_one_le_factorization (Nat.centralBinom_ne_zero n),
    Nat.centralBinom_eq_two_mul_choose, two_mul]
  let H := max (Nat.log p (n + n)) j + 1
  rw [Nat.factorization_choose' hp (show Nat.log p (n + n) < H by omega)]
  exact Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hj1, by omega⟩, by omega⟩⟩
