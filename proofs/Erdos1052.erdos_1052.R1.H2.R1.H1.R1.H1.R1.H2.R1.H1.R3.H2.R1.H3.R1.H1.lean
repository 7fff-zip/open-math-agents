import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R3_H2_R1_H3_R1

lemma dvd_of_mod {m t r a : ℕ} (hr : 1 < r) (hm : 2^m % r = 1) (ht : r ∣ 2^t+1) (ha : a % m = t) :
    r ∣ 2^a+1 := by
  have e : a = m * (a / m) + t := by rw [← ha]; exact (Nat.div_add_mod a m).symm
  have h1 : 2^m ≡ 1 [MOD r] := by
    unfold Nat.ModEq; rw [hm, Nat.mod_eq_of_lt hr]
  have h2 : 2^a+1 ≡ 2^t+1 [MOD r] := by
    rw [e, pow_add, pow_mul]
    have := ((h1.pow (a / m)).mul_right (2^t)).add_right 1
    simpa using this
  exact (Nat.modEq_zero_iff_dvd.mp (h2.trans (Nat.modEq_zero_iff_dvd.mpr ht)))

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R3_H2_R1_H3_R1.H1 := by
  intro a
  refine ⟨dvd_of_mod (by norm_num) (by norm_num) (by norm_num),
    dvd_of_mod (by norm_num) (by norm_num) (by norm_num),
    dvd_of_mod (by norm_num) (by norm_num) (by norm_num),
    dvd_of_mod (by norm_num) (by norm_num) (by norm_num),
    dvd_of_mod (by norm_num) (by norm_num) (by norm_num),
    dvd_of_mod (by norm_num) (by norm_num) (by norm_num),
    dvd_of_mod (by norm_num) (by decide) (by norm_num),
    dvd_of_mod (by norm_num) (by decide) (by norm_num)⟩
