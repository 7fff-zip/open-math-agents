import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H3_R1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R1.H2 := by
  intro n L _ h
  refine Nat.Coprime.symm (Nat.coprime_of_dvd ?_)
  intro p hp hd
  suffices ∀ k ≤ L, ¬ p ∣ n.choose k from this L le_rfl
  intro k
  induction k with
  | zero => simp [hp.not_dvd_one]
  | succ k ih =>
    intro hk hbad
    apply ih (by omega)
    apply (Nat.dvd_add_iff_left hbad).mpr
    rw [← Nat.choose_succ_succ']
    apply (Nat.mul_dvd_mul_iff_right (Nat.succ_pos k)).mp
    rw [← Nat.add_one_mul_choose_eq]
    exact dvd_mul_of_dvd_left
      ((mul_dvd_mul hd (Nat.dvd_factorial (Nat.succ_pos k) hk)).trans
        (by simpa [pow_two] using h)) _
