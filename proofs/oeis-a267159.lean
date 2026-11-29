import OMAStatements.S_oeis_a267159

set_option maxHeartbeats 0 in
open OMA.S_oeis_a267159 Finset PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a267159.main := by
  have U : ∀ t f, cell 107 t = f → cell 107 (t + 1) = fun i => ruleOut 107 (f (i - 1)) (f i) (f (i + 1)) := fun t f h => by subst h; rfl
  have s1 : cell 107 1 = fun x => decide ¬(x = 0 ∨ x = 1) := (U _ (fun x => decide (x = 0)) rfl).trans (by funext x; rcases (by omega : x < -3 ∨ x = -3 ∨ x = -2 ∨ x = -1 ∨ x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 ∨ x = 8 ∨ 8 < x) with h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> simp (disch := omega) only [ruleOut, decide_eq_true, decide_eq_false] <;> decide)
  have s2 : cell 107 2 = fun x => decide (x = -1 ∨ x = 1 ∨ x = 2) := (U _ _ s1).trans (by funext x; rcases (by omega : x < -3 ∨ x = -3 ∨ x = -2 ∨ x = -1 ∨ x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 ∨ x = 8 ∨ 8 < x) with h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> simp (disch := omega) only [ruleOut, decide_eq_true, decide_eq_false] <;> decide)
  have s3 : cell 107 3 = fun x => decide ¬(x = -1 ∨ x = 3) := (U _ _ s2).trans (by funext x; rcases (by omega : x < -3 ∨ x = -3 ∨ x = -2 ∨ x = -1 ∨ x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 ∨ x = 8 ∨ 8 < x) with h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> simp (disch := omega) only [ruleOut, decide_eq_true, decide_eq_false] <;> decide)
  have s4 : cell 107 4 = fun x => decide (x = -2 ∨ x = -1 ∨ x = 0 ∨ x = 2 ∨ x = 3 ∨ x = 4) := (U _ _ s3).trans (by funext x; rcases (by omega : x < -3 ∨ x = -3 ∨ x = -2 ∨ x = -1 ∨ x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 ∨ x = 8 ∨ 8 < x) with h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> simp (disch := omega) only [ruleOut, decide_eq_true, decide_eq_false] <;> decide)
  have s5 : cell 107 5 = fun x => decide ¬(x = -1 ∨ x = 3 ∨ x = 5) := (U _ _ s4).trans (by funext x; rcases (by omega : x < -3 ∨ x = -3 ∨ x = -2 ∨ x = -1 ∨ x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 ∨ x = 8 ∨ 8 < x) with h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> simp (disch := omega) only [ruleOut, decide_eq_true, decide_eq_false] <;> decide)
  have s6 : cell 107 6 = fun x => decide (x = -2 ∨ x = -1 ∨ x = 0 ∨ x = 2 ∨ x = 3 ∨ x = 5 ∨ x = 6) := (U _ _ s5).trans (by funext x; rcases (by omega : x < -3 ∨ x = -3 ∨ x = -2 ∨ x = -1 ∨ x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 ∨ x = 8 ∨ 8 < x) with h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> simp (disch := omega) only [ruleOut, decide_eq_true, decide_eq_false] <;> decide)
  have s7 : cell 107 (4 * 0 + 7) = fun x => decide ¬(x = 4 * ((0 : ℕ) : ℤ) + 7 ∨ x = 4 * ((0 : ℕ) : ℤ) - 1) := (U _ _ s6).trans (by funext x; rcases (by omega : x < -3 ∨ x = -3 ∨ x = -2 ∨ x = -1 ∨ x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 ∨ x = 8 ∨ 8 < x) with h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> simp (disch := omega) only [ruleOut, decide_eq_true, decide_eq_false] <;> decide)
  have T : ∀ j : ℤ, (∀ x, ruleOut 107 (decide ¬((x - 1) = 4 * j + 7 ∨ (x - 1) = 4 * j - 1)) (decide ¬(x = 4 * j + 7 ∨ x = 4 * j - 1)) (decide ¬((x + 1) = 4 * j + 7 ∨ (x + 1) = 4 * j - 1)) = decide (x = 4 * j + 8 ∨ x = 4 * j + 7 ∨ x = 4 * j + 6 ∨ x = 4 * j ∨ x = 4 * j - 1 ∨ x = 4 * j - 2)) ∧ (∀ x, ruleOut 107 (decide ((x - 1) = 4 * j + 8 ∨ (x - 1) = 4 * j + 7 ∨ (x - 1) = 4 * j + 6 ∨ (x - 1) = 4 * j ∨ (x - 1) = 4 * j - 1 ∨ (x - 1) = 4 * j - 2)) (decide (x = 4 * j + 8 ∨ x = 4 * j + 7 ∨ x = 4 * j + 6 ∨ x = 4 * j ∨ x = 4 * j - 1 ∨ x = 4 * j - 2)) (decide ((x + 1) = 4 * j + 8 ∨ (x + 1) = 4 * j + 7 ∨ (x + 1) = 4 * j + 6 ∨ (x + 1) = 4 * j ∨ (x + 1) = 4 * j - 1 ∨ (x + 1) = 4 * j - 2)) = decide ¬(x = 4 * j + 9 ∨ x = 4 * j + 7 ∨ x = 4 * j + 1 ∨ x = 4 * j - 1)) ∧
      (∀ x, ruleOut 107 (decide ¬((x - 1) = 4 * j + 9 ∨ (x - 1) = 4 * j + 7 ∨ (x - 1) = 4 * j + 1 ∨ (x - 1) = 4 * j - 1)) (decide ¬(x = 4 * j + 9 ∨ x = 4 * j + 7 ∨ x = 4 * j + 1 ∨ x = 4 * j - 1)) (decide ¬((x + 1) = 4 * j + 9 ∨ (x + 1) = 4 * j + 7 ∨ (x + 1) = 4 * j + 1 ∨ (x + 1) = 4 * j - 1)) = decide (x = 4 * j + 10 ∨ x = 4 * j + 9 ∨ x = 4 * j + 7 ∨ x = 4 * j + 6 ∨ x = 4 * j + 2 ∨ x = 4 * j + 1 ∨ x = 4 * j - 1 ∨ x = 4 * j - 2)) ∧ ∀ x, ruleOut 107 (decide ((x - 1) = 4 * j + 10 ∨ (x - 1) = 4 * j + 9 ∨ (x - 1) = 4 * j + 7 ∨ (x - 1) = 4 * j + 6 ∨ (x - 1) = 4 * j + 2 ∨ (x - 1) = 4 * j + 1 ∨ (x - 1) = 4 * j - 1 ∨ (x - 1) = 4 * j - 2)) (decide (x = 4 * j + 10 ∨ x = 4 * j + 9 ∨ x = 4 * j + 7 ∨ x = 4 * j + 6 ∨ x = 4 * j + 2 ∨ x = 4 * j + 1 ∨ x = 4 * j - 1 ∨ x = 4 * j - 2)) (decide ((x + 1) = 4 * j + 10 ∨ (x + 1) = 4 * j + 9 ∨ (x + 1) = 4 * j + 7 ∨ (x + 1) = 4 * j + 6 ∨ (x + 1) = 4 * j + 2 ∨ (x + 1) = 4 * j + 1 ∨ (x + 1) = 4 * j - 1 ∨ (x + 1) = 4 * j - 2)) = decide ¬(x = 4 * (j + 1) + 7 ∨ x = 4 * (j + 1) - 1) := fun j => by
    refine ⟨fun x => ?_, fun x => ?_, fun x => ?_, fun x => ?_⟩ <;>
    rcases (by omega : x < 4 * j - 4 ∨ x = 4 * j - 4 ∨ x = 4 * j - 3 ∨ x = 4 * j - 2 ∨ x = 4 * j - 1 ∨ x = 4 * j ∨ x = 4 * j + 1 ∨ x = 4 * j + 2 ∨ x = 4 * j + 3 ∨ x = 4 * j + 4 ∨ x = 4 * j + 5 ∨ x = 4 * j + 6 ∨ x = 4 * j + 7 ∨ x = 4 * j + 8 ∨ x = 4 * j + 9 ∨ x = 4 * j + 10 ∨ x = 4 * j + 11 ∨ x = 4 * j + 12 ∨ 4 * j + 12 < x) with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> first | omega | (simp (disch := omega) only [ruleOut, decide_eq_true, decide_eq_false] <;> decide)
  have so : ∀ j : ℕ, (cell 107 (4 * j + 7) = fun x => decide ¬(x = 4 * (j : ℤ) + 7 ∨ x = 4 * (j : ℤ) - 1)) ∧ (cell 107 (4 * j + 8) = fun x => decide (x = 4 * (j : ℤ) + 8 ∨ x = 4 * (j : ℤ) + 7 ∨ x = 4 * (j : ℤ) + 6 ∨ x = 4 * (j : ℤ) ∨ x = 4 * (j : ℤ) - 1 ∨ x = 4 * (j : ℤ) - 2)) ∧
      (cell 107 (4 * j + 9) = fun x => decide ¬(x = 4 * (j : ℤ) + 9 ∨ x = 4 * (j : ℤ) + 7 ∨ x = 4 * (j : ℤ) + 1 ∨ x = 4 * (j : ℤ) - 1)) ∧ cell 107 (4 * j + 10) = fun x => decide (x = 4 * (j : ℤ) + 10 ∨ x = 4 * (j : ℤ) + 9 ∨ x = 4 * (j : ℤ) + 7 ∨ x = 4 * (j : ℤ) + 6 ∨ x = 4 * (j : ℤ) + 2 ∨ x = 4 * (j : ℤ) + 1 ∨ x = 4 * (j : ℤ) - 1 ∨ x = 4 * (j : ℤ) - 2) := by
    intro j; induction j with
    | zero =>
      have h1 := (U _ _ s7).trans (funext (T 0).1); have h2 := (U _ _ h1).trans (funext (T 0).2.1)
      exact ⟨s7, h1, h2, (U _ _ h2).trans (funext (T 0).2.2.1)⟩
    | succ j ih =>
      have h : cell 107 (4 * (j + 1) + 7) = _ := (U _ _ ih.2.2.2).trans (funext (T j).2.2.2)
      have h1 := (U _ _ h).trans (funext fun x => by push_cast; exact (T (j + 1)).1 x)
      have h2 := (U _ _ h1).trans (funext (T _).2.1)
      exact ⟨by rw [h]; push_cast; rfl, h1, h2, (U _ _ h2).trans (funext (T _).2.2.1)⟩
  have K : ∀ (t : ℕ) (f g : ℕ → ℕ), (∀ k, k < 2 * t + 1 → (if cell 107 t ((k : ℤ) - t) then 1 else 0) + f k = g k) →
      onCount 107 t + ∑ k ∈ range (2 * t + 1), f k = ∑ k ∈ range (2 * t + 1), g k := fun t f g h => by
    rw [onCount, ← sum_add_distrib]; exact sum_congr rfl fun k hk => h k (mem_range.1 hk)
  have ccf : ∀ j, onCount 107 (4 * j + 7) = 8 * j + 13 ∧ onCount 107 (4 * j + 8) = 6 ∧ onCount 107 (4 * j + 9) = 8 * j + 15 ∧ onCount 107 (4 * j + 10) = 8 := fun j => by
    refine ⟨?_, ?_, ?_, ?_⟩
    · have := K _ (fun k => (if k = 8 * j + 14 then 1 else 0) + (if k = 8 * j + 6 then 1 else 0)) (fun _ => 1) fun k hk => by rw [(so j).1]; simp only [decide_eq_true_eq]; split_ifs <;> omega
      simp (disch := omega) only [sum_add_distrib, sum_ite_eq', mem_range, if_pos, sum_const, card_range, smul_eq_mul, mul_one, sum_const_zero, add_zero] at this; omega
    · have := K _ (fun _ => 0) (fun k => (if k = 8 * j + 16 then 1 else 0) + (if k = 8 * j + 15 then 1 else 0) + (if k = 8 * j + 14 then 1 else 0) + (if k = 8 * j + 8 then 1 else 0) + (if k = 8 * j + 7 then 1 else 0) + (if k = 8 * j + 6 then 1 else 0)) fun k hk => by rw [(so j).2.1]; simp only [decide_eq_true_eq]; split_ifs <;> omega
      simp (disch := omega) only [sum_add_distrib, sum_ite_eq', mem_range, if_pos, sum_const, card_range, smul_eq_mul, mul_one, sum_const_zero, add_zero] at this; omega
    · have := K _ (fun k => (if k = 8 * j + 18 then 1 else 0) + (if k = 8 * j + 16 then 1 else 0) + (if k = 8 * j + 10 then 1 else 0) + (if k = 8 * j + 8 then 1 else 0)) (fun _ => 1) fun k hk => by rw [(so j).2.2.1]; simp only [decide_eq_true_eq]; split_ifs <;> omega
      simp (disch := omega) only [sum_add_distrib, sum_ite_eq', mem_range, if_pos, sum_const, card_range, smul_eq_mul, mul_one, sum_const_zero, add_zero] at this; omega
    · have := K _ (fun _ => 0) (fun k => (if k = 8 * j + 20 then 1 else 0) + (if k = 8 * j + 19 then 1 else 0) + (if k = 8 * j + 17 then 1 else 0) + (if k = 8 * j + 16 then 1 else 0) + (if k = 8 * j + 12 then 1 else 0) + (if k = 8 * j + 11 then 1 else 0) + (if k = 8 * j + 9 then 1 else 0) + (if k = 8 * j + 8 then 1 else 0)) fun k hk => by rw [(so j).2.2.2]; simp only [decide_eq_true_eq]; split_ifs <;> omega
      simp (disch := omega) only [sum_add_distrib, sum_ite_eq', mem_range, if_pos, sum_const, card_range, smul_eq_mul, mul_one, sum_const_zero, add_zero] at this; omega
  have P4 : ∀ t, 7 ≤ t → onCount 107 (t + 4) = onCount 107 t + 8 * (t % 2) := fun t ht => by
    obtain ⟨j, rfl | rfl | rfl | rfl⟩ : ∃ j, t = 4 * j + 7 ∨ t = 4 * j + 8 ∨ t = 4 * j + 9 ∨ t = 4 * j + 10 := ⟨(t - 7) / 4, by omega⟩
    · rw [show 4 * j + 7 + 4 = 4 * (j + 1) + 7 by ring, (ccf _).1, (ccf _).1]; omega
    · rw [show 4 * j + 8 + 4 = 4 * (j + 1) + 8 by ring, (ccf _).2.1, (ccf _).2.1]; omega
    · rw [show 4 * j + 9 + 4 = 4 * (j + 1) + 9 by ring, (ccf _).2.2.1, (ccf _).2.2.1]; omega
    · rw [show 4 * j + 10 + 4 = 4 * (j + 1) + 10 by ring, (ccf _).2.2.2, (ccf _).2.2.2]; omega
  have R : ∀ m, a (m + 1) = a m + onCount 107 (m + 1) := fun m => sum_range_succ _ _
  have rq : ∀ n, 13 ≤ n → (a n : ℚ) = a (n - 1) + a (n - 2) - a (n - 3) + a (n - 4) - a (n - 5) - a (n - 6) + a (n - 7) := fun n hn => by
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 13 := ⟨n - 13, by omega⟩
    have : onCount 107 (k + 11) = onCount 107 (k + 7) + 8 * ((k + 7) % 2) := P4 _ (by omega); have : onCount 107 (k + 13) = onCount 107 (k + 9) + 8 * ((k + 9) % 2) := P4 _ (by omega); have : a (k + 7) = a (k + 6) + onCount 107 (k + 7) := R _; have : a (k + 8) = a (k + 7) + onCount 107 (k + 8) := R _; have : a (k + 9) = a (k + 8) + onCount 107 (k + 9) := R _; have : a (k + 10) = a (k + 9) + onCount 107 (k + 10) := R _; have : a (k + 11) = a (k + 10) + onCount 107 (k + 11) := R _; have : a (k + 12) = a (k + 11) + onCount 107 (k + 12) := R _; have : a (k + 13) = a (k + 12) + onCount 107 (k + 13) := R _
    exact_mod_cast (by omega : a (k + 13) = a (k + 12) + a (k + 11) - a (k + 10) + a (k + 9) - a (k + 8) - a (k + 7) + a (k + 6))
  refine ⟨rq, ?_⟩
  obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ : a 0 = 1 ∧ a 1 = 2 ∧ a 2 = 5 ∧ a 3 = 10 ∧ a 4 = 16 ∧ a 5 = 24 ∧ a 6 = 31 := by decide +kernel
  have c0 := ccf 0; have c1 := ccf 1; norm_num at c0 c1
  obtain ⟨h7, h8, h9, h10, h11, h12⟩ : a 7 = 44 ∧ a 8 = 50 ∧ a 9 = 65 ∧ a 10 = 73 ∧ a 11 = 94 ∧ a 12 = 100 := by
    have : a 7 = a 6 + onCount 107 7 := R _; have : a 8 = a 7 + onCount 107 8 := R _; have : a 9 = a 8 + onCount 107 9 := R _; have : a 10 = a 9 + onCount 107 10 := R _; have : a 11 = a 10 + onCount 107 11 := R _; have : a 12 = a 11 + onCount 107 12 := R _; omega
  generalize hg : (fun n => (a n : ℚ)) = g
  have hr : ∀ k, g (k + 13) = g (k + 12) + g (k + 11) - g (k + 10) + g (k + 9) - g (k + 8) - g (k + 7) + g (k + 6) := fun k => by
    subst hg; exact rq (k + 13) (by omega)
  obtain ⟨g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12⟩ : g 0 = 1 ∧ g 1 = 2 ∧ g 2 = 5 ∧ g 3 = 10 ∧ g 4 = 16 ∧ g 5 = 24 ∧ g 6 = 31 ∧ g 7 = 44 ∧ g 8 = 50 ∧ g 9 = 65 ∧ g 10 = 73 ∧ g 11 = 94 ∧ g 12 = 100 := by
    subst hg; simp [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12]
  have e : ∀ (c:ℕ) [c.AtLeastTwo] k (p : ℚ⟦X⟧), coeff k (OfNat.ofNat c * p) = OfNat.ofNat c * coeff k p :=
    fun c _ k p => by rw [← map_ofNat C, coeff_C_mul]
  ext k
  rw [show ∀ g : ℚ⟦X⟧, g * ((1 - X) ^ 3 * (1 + X) ^ 2 * (1 + X ^ 2)) = g - g * X - g * X ^ 2 + g * X ^ 3 - g * X ^ 4 + g * X ^ 5 + g * X ^ 6 - g * X ^ 7 by intro; ring]
  rcases k with _|_|_|_|_|_|_|_|_|_|_|_|_|k <;> simp [e, coeff_mul_X_pow', coeff_X_pow, coeff_X, coeff_zero_mul_X, coeff_one, g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, hr, -coeff_zero_eq_constantCoeff] <;> norm_num
  ring
