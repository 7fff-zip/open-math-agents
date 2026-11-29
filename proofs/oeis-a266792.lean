import OMAStatements.S_oeis_a266792

open OMA.S_oeis_a266792 Finset PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a266792.main := by
  have U : ∀ t f, cell 61 t = f → cell 61 (t + 1) = fun i => ruleOut 61 (f (i - 1)) (f i) (f (i + 1)) := fun t f h => by subst h; rfl
  have s1 : cell 61 1 = fun x => decide ¬(x = -1) := (U _ (fun x => decide (x = 0)) rfl).trans (by funext x; rcases (by omega : x < -4 ∨ x = -4 ∨ x = -3 ∨ x = -2 ∨ x = -1 ∨ x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ 3 < x) with h|h|h|h|h|h|h|h|h|h <;> simp (disch := omega) only [ruleOut, decide_eq_true, decide_eq_false] <;> decide)
  have s2 : cell 61 2 = fun x => decide (-1 ≤ x ∧ x ≤ 0) := (U _ _ s1).trans (by funext x; rcases (by omega : x < -4 ∨ x = -4 ∨ x = -3 ∨ x = -2 ∨ x = -1 ∨ x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ 3 < x) with h|h|h|h|h|h|h|h|h|h <;> simp (disch := omega) only [ruleOut, decide_eq_true, decide_eq_false] <;> decide)
  have s3 : cell 61 3 = fun x => decide ¬(x = -2 ∨ x = 0) := (U _ _ s2).trans (by funext x; rcases (by omega : x < -4 ∨ x = -4 ∨ x = -3 ∨ x = -2 ∨ x = -1 ∨ x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ 3 < x) with h|h|h|h|h|h|h|h|h|h <;> simp (disch := omega) only [ruleOut, decide_eq_true, decide_eq_false] <;> decide)
  have s4 : cell 61 4 = fun x => decide (-2 ≤ x ∧ x ≤ 1) := (U _ _ s3).trans (by funext x; rcases (by omega : x < -4 ∨ x = -4 ∨ x = -3 ∨ x = -2 ∨ x = -1 ∨ x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ 3 < x) with h|h|h|h|h|h|h|h|h|h <;> simp (disch := omega) only [ruleOut, decide_eq_true, decide_eq_false] <;> decide)
  have s5 : cell 61 (2 * 0 + 5) = fun x => decide ¬(x = -((0 : ℕ) : ℤ) - 3 ∨ (-((0 : ℕ) : ℤ) - 1 ≤ x ∧ x ≤ -((0 : ℕ) : ℤ) + 1)) := (U _ _ s4).trans (by funext x; rcases (by omega : x < -4 ∨ x = -4 ∨ x = -3 ∨ x = -2 ∨ x = -1 ∨ x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ 3 < x) with h|h|h|h|h|h|h|h|h|h <;> simp (disch := omega) only [ruleOut, decide_eq_true, decide_eq_false] <;> decide)
  have T : ∀ j : ℤ, 0 ≤ j → (∀ x, ruleOut 61 (decide ¬((x - 1) = -j - 3 ∨ (-j - 1 ≤ (x - 1) ∧ (x - 1) ≤ -j + 1))) (decide ¬(x = -j - 3 ∨ (-j - 1 ≤ x ∧ x ≤ -j + 1))) (decide ¬((x + 1) = -j - 3 ∨ (-j - 1 ≤ (x + 1) ∧ (x + 1) ≤ -j + 1))) = decide (-j - 3 ≤ x ∧ x ≤ -j ∨ x = -j + 2)) ∧ ∀ x, ruleOut 61 (decide (-j - 3 ≤ (x - 1) ∧ (x - 1) ≤ -j ∨ (x - 1) = -j + 2)) (decide (-j - 3 ≤ x ∧ x ≤ -j ∨ x = -j + 2)) (decide (-j - 3 ≤ (x + 1) ∧ (x + 1) ≤ -j ∨ (x + 1) = -j + 2)) = decide ¬(x = -(j + 1) - 3 ∨ (-(j + 1) - 1 ≤ x ∧ x ≤ -(j + 1) + 1)) := fun j hj => by
    refine ⟨fun x => ?_, fun x => ?_⟩ <;>
    rcases (by omega : x < -j - 5 ∨ x = -j - 5 ∨ x = -j - 4 ∨ x = -j - 3 ∨ x = -j - 2 ∨ x = -j - 1 ∨ x = -j  ∨ x = -j + 1 ∨ x = -j + 2 ∨ x = -j + 3 ∨ -j + 3 < x) with h|h|h|h|h|h|h|h|h|h|h <;> first | omega | (simp (disch := omega) only [ruleOut, decide_eq_true, decide_eq_false] <;> decide)
  have F : ∀ j : ℕ, (cell 61 (2 * j + 5) = fun x => decide ¬(x = -(j : ℤ) - 3 ∨ (-(j : ℤ) - 1 ≤ x ∧ x ≤ -(j : ℤ) + 1))) ∧ cell 61 (2 * j + 6) = fun x => decide (-(j : ℤ) - 3 ≤ x ∧ x ≤ -(j : ℤ) ∨ x = -(j : ℤ) + 2) := by
    intro j; induction j with
    | zero => exact ⟨s5, (U _ _ s5).trans (funext (T 0 le_rfl).1)⟩
    | succ j ih =>
      have h : cell 61 (2 * (j + 1) + 5) = _ := (U _ _ ih.2).trans (funext (T j (by omega)).2)
      exact ⟨by rw [h]; push_cast; rfl, (U _ _ h).trans (funext fun x => by push_cast; exact (T (j + 1) (by omega)).1 x)⟩
  have K : ∀ (t : ℕ) (f g : ℕ → ℕ), (∀ k, k < 2 * t + 1 → (if cell 61 t ((k : ℤ) - t) then 1 else 0) + f k = g k) →
      onCount 61 t + ∑ k ∈ range (2 * t + 1), f k = ∑ k ∈ range (2 * t + 1), g k := fun t f g h => by
    rw [onCount, ← sum_add_distrib]; exact sum_congr rfl fun k hk => h k (mem_range.1 hk)
  have cf : ∀ n, 5 ≤ n → (a n : ℚ) = (n : ℚ) + 1 - (-1 : ℚ) ^ n * ((n : ℚ) - 4) := fun n hn => by
    obtain ⟨j, rfl | rfl⟩ : ∃ j, n = 2 * j + 5 ∨ n = 2 * j + 6 := ⟨(n - 5) / 2, by omega⟩
    · have := K _ (fun k => (if k = j + 2 then 1 else 0) + (if k = j + 4 then 1 else 0) + (if k = j + 5 then 1 else 0) + (if k = j + 6 then 1 else 0)) (fun _ => 1) fun k hk => by rw [(F j).1]; simp only [decide_eq_true_eq]; split_ifs <;> omega
      simp (disch := omega) only [sum_add_distrib, sum_ite_eq', mem_range, if_pos, sum_const, card_range, smul_eq_mul, mul_one, sum_const_zero, add_zero] at this
      rw [a, Odd.neg_one_pow (⟨j + 2, by ring⟩ : Odd (2 * j + 5)), show onCount 61 (2 * j + 5) = 4 * j + 7 by omega]; push_cast; ring
    · have := K _ (fun _ => 0) (fun k => (if k = j + 3 then 1 else 0) + (if k = j + 4 then 1 else 0) + (if k = j + 5 then 1 else 0) + (if k = j + 6 then 1 else 0) + (if k = j + 8 then 1 else 0)) fun k hk => by rw [(F j).2]; simp only [decide_eq_true_eq]; split_ifs <;> omega
      simp (disch := omega) only [sum_add_distrib, sum_ite_eq', mem_range, if_pos, sum_const, card_range, smul_eq_mul, mul_one, sum_const_zero, add_zero] at this
      rw [a, Even.neg_one_pow (⟨j + 3, by ring⟩ : Even (2 * j + 6)), show onCount 61 (2 * j + 6) = 5 by omega]; push_cast; ring
  refine ⟨cf, fun n hn => ?_, ?_⟩
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 9 := ⟨n - 9, by omega⟩
    rw [cf _ (by omega), show k + 9 - 2 = k + 7 by omega, show k + 9 - 4 = k + 5 by omega, cf _ (by omega), cf _ (by omega)]; push_cast; ring
  obtain ⟨h0, h1, h2, h3, h4⟩ : a 0 = 1 ∧ a 1 = 2 ∧ a 2 = 2 ∧ a 3 = 5 ∧ a 4 = 4 := by decide +kernel
  generalize hg : (fun n => (a n : ℚ)) = g
  have hr : ∀ k, g (k + 9) = 2 * g (k + 7) - g (k + 5) := fun k => by
    subst hg; simp only [cf _ (by omega : 5 ≤ k + 9), cf _ (by omega : 5 ≤ k + 7), cf _ (by omega : 5 ≤ k + 5)]; push_cast; ring
  obtain ⟨g0, g1, g2, g3, g4, g5, g6, g7, g8⟩ : g 0 = 1 ∧ g 1 = 2 ∧ g 2 = 2 ∧ g 3 = 5 ∧ g 4 = 4 ∧ g 5 = 7 ∧ g 6 = 5 ∧ g 7 = 11 ∧ g 8 = 5 := by
    subst hg; refine ⟨by simp [h0], by simp [h1], by simp [h2], by simp [h3], by simp [h4], (cf 5 le_rfl).trans (by norm_num), (cf 6 (by omega)).trans (by norm_num),
      (cf 7 (by omega)).trans (by norm_num), (cf 8 (by omega)).trans (by norm_num)⟩
  have e : ∀ (c:ℕ) [c.AtLeastTwo] k (p : ℚ⟦X⟧), coeff k (OfNat.ofNat c * p) = OfNat.ofNat c * coeff k p :=
    fun c _ k p => by rw [← map_ofNat C, coeff_C_mul]
  ext k
  rw [show ∀ g : ℚ⟦X⟧, g * ((1 - X) ^ 2 * (1 + X) ^ 2) = g - 2 * (g * X ^ 2) + g * X ^ 4 by intro; ring]
  rcases k with _|_|_|_|_|_|_|_|_|k <;> simp [e, coeff_mul_X_pow', coeff_X_pow, coeff_X, coeff_one, g0, g1, g2, g3, g4, g5, g6, g7, g8, hr, -coeff_zero_eq_constantCoeff] <;> norm_num
