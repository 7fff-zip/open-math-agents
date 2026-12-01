import OMAReductions.R_oeis_a336744_R1
open OMA.S_oeis_a336744

lemma ssq_step (b m : ℕ) (hb : 2 ≤ b) (hm : 0 < m) :
    Ssq b m = (m % b) ^ 2 + Ssq b (m / b) := by
  unfold Ssq
  rw [Nat.digits_def' (by omega) hm]
  simp

lemma ssq_zero (b : ℕ) : Ssq b 0 = 0 := by
  simp [Ssq]

lemma ssq_pos (b : ℕ) (hb : 2 ≤ b) : ∀ m, 1 ≤ m → 1 ≤ Ssq b m := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm
    rw [ssq_step b m hb (by omega)]
    by_cases hc : m % b = 0
    · have hq : 1 ≤ m / b := by
        rw [Nat.one_le_div_iff (by omega)]
        have := Nat.mod_add_div m b
        rcases Nat.eq_zero_or_pos (m / b) with h | h
        · rw [h] at this; omega
        · nlinarith
      have := ih (m / b) (Nat.div_lt_self (by omega) (by omega)) hq
      omega
    · have : 1 ≤ (m % b) ^ 2 := Nat.one_le_pow _ _ (by omega)
      omega

lemma reach (b N : ℕ) (hb : 2 ≤ b) (hdec : ∀ m, N ≤ m → Ssq b m < m)
    (hsmall : ∀ m < N, 1 ≤ m → ∃ t, (Ssq b)^[t] m = 1) :
    ∀ m, 1 ≤ m → ∃ t, (Ssq b)^[t] m = 1 := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm
    by_cases h : m < N
    · exact hsmall m h hm
    · obtain ⟨t, ht⟩ := ih (Ssq b m) (hdec m (by omega)) (ssq_pos b hb m hm)
      exact ⟨t + 1, by rw [Function.iterate_succ_apply]; exact ht⟩

lemma ssq2_le : ∀ m, Ssq 2 m ≤ m := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h; simp [ssq_zero]
    · rw [ssq_step 2 m le_rfl h]
      have h1 := ih (m / 2) (Nat.div_lt_self h (by norm_num))
      have h2 : m % 2 < 2 := Nat.mod_lt _ (by norm_num)
      have h3 : (m % 2) ^ 2 = m % 2 := by
        interval_cases (m % 2) <;> norm_num
      omega

lemma ssq2_lt (m : ℕ) (hm : 2 ≤ m) : Ssq 2 m < m := by
  rw [ssq_step 2 m le_rfl (by omega)]
  have h1 := ssq2_le (m / 2)
  have h2 : m % 2 < 2 := Nat.mod_lt _ (by norm_num)
  have h3 : (m % 2) ^ 2 = m % 2 := by
    interval_cases (m % 2) <;> norm_num
  omega

lemma ssq4_small : ∀ m < 8, Ssq 4 m ≤ m + 9 := by decide +kernel

lemma ssq4_le : ∀ m, Ssq 4 m ≤ m + 9 := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    by_cases hm : m < 8
    · exact ssq4_small m hm
    · rw [ssq_step 4 m (by norm_num) (by omega)]
      have h1 := ih (m / 4) (Nat.div_lt_self (by omega) (by norm_num))
      have h2 : m % 4 < 4 := Nat.mod_lt _ (by norm_num)
      have h4 := Nat.mod_add_div m 4
      have h5 : 2 ≤ m / 4 := by omega
      have h3 : (m % 4) ^ 2 ≤ 6 + m % 4 := by
        interval_cases (m % 4) <;> norm_num
      omega

lemma ssq4_lt (m : ℕ) (hm : 28 ≤ m) : Ssq 4 m < m := by
  rw [ssq_step 4 m (by norm_num) (by omega)]
  have h1 := ssq4_le (m / 4)
  have h2 : m % 4 < 4 := Nat.mod_lt _ (by norm_num)
  have h4 := Nat.mod_add_div m 4
  have h3 : (m % 4) ^ 2 ≤ 9 := by
    interval_cases (m % 4) <;> norm_num
  omega

lemma small4 : ∀ m < 28, 1 ≤ m → ∃ t < 20, (Ssq 4)^[t] m = 1 := by decide +kernel

theorem OMA.solution : OMA.R_oeis_a336744_R1.H1 := by
  intro b hb
  rcases hb with rfl | rfl
  · refine ⟨by decide +kernel, ?_⟩
    exact reach 2 2 le_rfl ssq2_lt (fun m hm h1 => ⟨0, by
      have : m = 1 := by omega
      subst this; rfl⟩)
  · refine ⟨by decide +kernel, ?_⟩
    exact reach 4 28 (by norm_num) ssq4_lt (fun m hm h1 => by
      obtain ⟨t, -, ht⟩ := small4 m hm h1
      exact ⟨t, ht⟩)
