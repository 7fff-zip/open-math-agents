import OMAReductions.R_oeis_a072669_R1

theorem OMA.solution : OMA.R_oeis_a072669_R1.H2 := by
  intro n hn hn2
  have hne : n ≠ 2 := by
    rintro rfl
    norm_num at hn2
  have hodd : n % 2 = 1 := hn.eq_two_or_odd.resolve_left hne
  have hn1 : ¬ (n + 1).Prime := by
    intro h
    have hdvd : 2 ∣ n + 1 := Nat.dvd_of_mod_eq_zero (by omega)
    have h12 := h.eq_one_or_self_of_dvd 2 hdvd
    have := hn.two_le
    omega
  have hc : Nat.count Nat.Prime (n + 2) = Nat.count Nat.Prime n + 1 := by
    rw [Nat.count_succ, Nat.count_succ]
    simp [hn, hn1]
  refine ⟨Nat.count Nat.Prime n, Nat.nth_count hn, ?_⟩
  rw [← hc]
  exact Nat.nth_count hn2
