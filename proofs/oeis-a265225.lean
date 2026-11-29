import OMAStatements.S_oeis_a265225


namespace OMA.P_oeis_a265225

open OMA.S_oeis_a265225 PowerSeries

lemma ruleOut_eq (l c r : Bool) : ruleOut l c r = ((l || r) ^^ c) := by
  cases l <;> cases c <;> cases r <;> decide

lemma bool_lemma (P1 P2 P3 : Prop) [Decidable P1] [Decidable P2] [Decidable P3] :
    ((decide P1 || decide P2) ^^ decide P3) =
      decide (((P1 ∨ P2) ∧ ¬P3) ∨ (P3 ∧ ¬(P1 ∨ P2))) := by
  by_cases h1 : P1 <;> by_cases h2 : P2 <;> by_cases h3 : P3 <;> simp [h1, h2, h3]

/-- Closed form of the automaton. -/
def g (n : ℕ) (i : ℤ) : Bool :=
  if n % 2 = 0 then decide (-(n : ℤ) ≤ i ∧ i ≤ n ∧ (i - n) % 4 = 0)
  else decide (-(n : ℤ) ≤ i ∧ i ≤ n ∧ (i + n) % 4 < 3)

lemma cell_eq : ∀ n i, cell n i = g n i := by
  intro n
  induction n with
  | zero =>
    intro i
    simp only [cell, g, Nat.zero_mod, if_true, CharP.cast_eq_zero, neg_zero, sub_zero]
    by_cases h : i = 0
    · subst h; decide
    · rw [decide_eq_false h, decide_eq_false (by omega)]
  | succ n ih =>
    intro i
    rw [cell, ih, ih, ih, ruleOut_eq]
    rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · simp only [g, show 2 * k % 2 = 0 by omega, show (2 * k + 1) % 2 ≠ 0 by omega, if_true,
        if_false]
      push_cast
      rw [bool_lemma]
      exact decide_eq_decide.mpr (by omega)
    · simp only [g, show (2 * k + 1) % 2 ≠ 0 by omega, show (2 * k + 1 + 1) % 2 = 0 by omega,
        if_true, if_false]
      push_cast
      rw [bool_lemma]
      exact decide_eq_decide.mpr (by omega)

lemma count0 (k : ℕ) :
    ∑ j ∈ Finset.range (4 * k + 1), (if j % 4 = 0 then (1 : ℤ) else 0) = k + 1 := by
  induction k with
  | zero => simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
  | succ k ih =>
    rw [show 4 * (k + 1) + 1 = 4 * k + 1 + 1 + 1 + 1 + 1 by ring, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
    push_cast
    ring

lemma count1 (k : ℕ) :
    ∑ j ∈ Finset.range (4 * k + 3), (if j % 4 < 3 then (1 : ℤ) else 0) = 3 * (k + 1) := by
  induction k with
  | zero => simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
  | succ k ih =>
    rw [show 4 * (k + 1) + 3 = 4 * k + 3 + 1 + 1 + 1 + 1 by ring, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      if_neg (by omega), if_pos (by omega), if_pos (by omega), if_pos (by omega)]
    push_cast
    ring

lemma onCount_even (k : ℕ) : onCount (2 * k) = k + 1 := by
  rw [onCount, show 2 * (2 * k) + 1 = 4 * k + 1 by ring, ← count0 k]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' := Finset.mem_range.mp hj
  rw [cell_eq]
  simp only [g, show 2 * k % 2 = 0 by omega, if_true]
  push_cast
  congr 1
  apply propext
  rw [decide_eq_true_iff]
  omega

lemma onCount_odd (k : ℕ) : onCount (2 * k + 1) = 3 * (k + 1) := by
  rw [onCount, show 2 * (2 * k + 1) + 1 = 4 * k + 3 by ring, ← count1 k]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' := Finset.mem_range.mp hj
  rw [cell_eq]
  simp only [g, show (2 * k + 1) % 2 ≠ 0 by omega, if_false]
  push_cast
  congr 1
  apply propext
  rw [decide_eq_true_iff]
  omega

lemma a_pair (k : ℕ) : a (2 * k) = (2 * k + 1) + (2 * k + 1) * k ∧
    a (2 * k + 1) = (2 * k + 2) + (2 * k + 2) * (k + 1) := by
  induction k with
  | zero =>
    refine ⟨?_, ?_⟩
    · simp [a, onCount_even 0]
    · rw [a, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
      have h0 := onCount_even 0
      have h1 := onCount_odd 0
      simp only [mul_zero, zero_add] at h0 h1 ⊢
      rw [h0, h1]
      norm_num
  | succ k ih =>
    have e1 : a (2 * (k + 1)) = a (2 * k + 1) + onCount (2 * (k + 1)) := by
      rw [a, show 2 * (k + 1) + 1 = (2 * k + 1 + 1) + 1 by ring, Finset.sum_range_succ]
      rfl
    have e2 : a (2 * (k + 1) + 1) = a (2 * (k + 1)) + onCount (2 * (k + 1) + 1) := by
      rw [a, Finset.sum_range_succ]
      rfl
    have h1 : a (2 * (k + 1)) = (2 * (k + 1) + 1 : ℕ) + ((2 * (k + 1) + 1 : ℕ) : ℤ) * (k + 1 : ℕ) := by
      rw [e1, ih.2, onCount_even]
      push_cast
      ring
    refine ⟨by rw [h1]; push_cast; ring, ?_⟩
    rw [e2, h1, onCount_odd]
    push_cast
    ring

lemma a_closed (n : ℕ) : a n = (n : ℤ) + 1 + ((n : ℤ) + 1) * (((n + 1) / 2 : ℕ) : ℤ) := by
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · rw [(a_pair k).1, show (2 * k + 1) / 2 = k by omega]
    push_cast
    ring
  · rw [(a_pair k).2, show (2 * k + 1 + 1) / 2 = k + 1 by omega]
    push_cast
    ring

lemma a_rat (n : ℕ) : (a n : ℚ) = ((n : ℚ) + 1) * (2 * (n : ℚ) - (-1 : ℚ) ^ n + 5) / 4 := by
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · rw [(a_pair k).1, pow_mul]
    push_cast
    norm_num
    ring
  · rw [(a_pair k).2, pow_succ, pow_mul]
    push_cast
    norm_num
    ring

lemma a_rec (n : ℕ) (hn : 5 ≤ n) :
    a n = a (n - 1) + 2 * a (n - 2) - 2 * a (n - 3) - a (n - 4) + a (n - 5) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
  have h : ∀ j, j ≤ 5 → ((a (m + 5 - j) : ℤ) : ℚ) =
      ((m + 5 - j : ℕ) + 1 : ℚ) * (2 * ((m + 5 - j : ℕ) : ℚ) - (-1 : ℚ) ^ (m + 5 - j) + 5) / 4 :=
    fun j _ => a_rat _
  have h0 := a_rat (m + 5)
  have h1 := h 1 (by norm_num)
  have h2 := h 2 (by norm_num)
  have h3 := h 3 (by norm_num)
  have h4 := h 4 (by norm_num)
  have h5 := h 5 (by norm_num)
  simp only [show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega,
    show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega,
    show m + 5 - 5 = m by omega] at h1 h2 h3 h4 h5 ⊢
  have key : ((a (m + 5) : ℤ) : ℚ) = ((a (m + 4) + 2 * a (m + 3) - 2 * a (m + 2) - a (m + 1)
      + a m : ℤ) : ℚ) := by
    push_cast
    rw [h0, h1, h2, h3, h4, h5]
    simp only [pow_succ]
    push_cast
    ring
  exact_mod_cast key

lemma a_small : a 0 = 1 ∧ a 1 = 4 ∧ a 2 = 6 ∧ a 3 = 12 ∧ a 4 = 15 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rw [a_closed] <;> norm_num

theorem key :
    (∀ n : ℕ, (a n : ℚ) = ((n : ℚ)+1)*(2*(n : ℚ)-(-1 : ℚ)^n+5)/4) ∧
    (∀ n : ℕ, 5 ≤ n → a n = a (n-1) + 2*a (n-2) - 2*a (n-3) - a (n-4) + a (n-5)) ∧
    (PowerSeries.mk (fun n => (a n : ℚ)) * ((1-X)^3*(1+X)^2 : ℚ⟦X⟧) = 1+3*X) ∧
    (∀ n : ℕ, a n = (n : ℤ)+1+((n : ℤ)+1)*(((n+1)/2 : ℕ) : ℤ)) ∧
    (∀ n : ℕ, a n = (a093353 n : ℤ) + n + 1) := by
  refine ⟨a_rat, a_rec, ?_, a_closed, ?_⟩
  · have hp : ((1 - X) ^ 3 * (1 + X) ^ 2 : ℚ⟦X⟧) =
        1 - X - C (2 : ℚ) * X ^ 2 + C (2 : ℚ) * X ^ 3 + X ^ 4 - X ^ 5 := by
      simp only [map_ofNat]
      ring
    have hq : (1 + 3 * X : ℚ⟦X⟧) = 1 + C (3 : ℚ) * X := by rw [map_ofNat]
    rw [hp, hq]
    ext n
    simp only [mul_sub, mul_add, mul_one, map_sub, map_add]
    rw [show (PowerSeries.mk fun n => (a n : ℚ)) * (C (2 : ℚ) * X ^ 2) =
        C (2 : ℚ) * ((PowerSeries.mk fun n => (a n : ℚ)) * X ^ 2) by ring,
      show (PowerSeries.mk fun n => (a n : ℚ)) * (C (2 : ℚ) * X ^ 3) =
        C (2 : ℚ) * ((PowerSeries.mk fun n => (a n : ℚ)) * X ^ 3) by ring,
      show (PowerSeries.mk fun n => (a n : ℚ)) * X = (PowerSeries.mk fun n => (a n : ℚ)) * X ^ 1
        by ring]
    simp only [coeff_C_mul, coeff_mul_X_pow', coeff_mk, coeff_one, coeff_X]
    rcases Nat.lt_or_ge n 5 with h | h
    · obtain ⟨h0, h1, h2, h3, h4⟩ := a_small
      interval_cases n <;> simp [h0, h1, h2, h3, h4] <;> norm_num
    · have hr := a_rec n h
      rw [if_pos (by omega), if_pos (by omega), if_pos (by omega), if_pos (by omega),
        if_pos (by omega)]
      have hn0 : n ≠ 0 := by omega
      have hn1 : n ≠ 1 := by omega
      simp only [hn0, hn1, if_false, mul_zero, add_zero]
      have hq : ((a n : ℤ) : ℚ) = ((a (n - 1) + 2 * a (n - 2) - 2 * a (n - 3) - a (n - 4)
          + a (n - 5) : ℤ) : ℚ) := by rw [hr]
      push_cast at hq
      linarith
  · intro n
    rw [a_closed, a093353]
    rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · rw [show (2 * k + 1) / 2 = k by omega, show 2 * k % 2 = 0 by omega, add_zero,
        show 2 * k * (2 * k + 1) = 2 * (k * (2 * k + 1)) by ring, Nat.mul_div_cancel_left _
          (by norm_num)]
      push_cast
      ring
    · rw [show (2 * k + 1 + 1) / 2 = k + 1 by omega, show (2 * k + 1) % 2 = 1 by omega,
        show (2 * k + 1 + 1) * (2 * k + 1 + 1) = 2 * ((k + 1) * (2 * k + 2)) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
      push_cast
      ring

end OMA.P_oeis_a265225

theorem OMA.solution : type_of% @OMA.S_oeis_a265225.main := OMA.P_oeis_a265225.key
