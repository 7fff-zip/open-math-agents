import OMAStatements.S_oeis_a266614

open OMA.S_oeis_a266614 Finset PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a266614.main := by
  have U : ∀ t f, cell 41 t = f → cell 41 (t + 1) = fun i => ruleOut 41 (f (i - 1)) (f i) (f (i + 1)) := fun t f h => by subst h; rfl
  have T : ∀ k : ℤ, (∀ x, ruleOut 41 (decide ((x - 1) = 4 * k)) (decide (x = 4 * k)) (decide ((x + 1) = 4 * k)) = decide ¬(4 * k - 1 ≤ x ∧ x ≤ 4 * k + 1)) ∧ (∀ x, ruleOut 41 (decide ¬(4 * k - 1 ≤ (x - 1) ∧ (x - 1) ≤ 4 * k + 1)) (decide ¬(4 * k - 1 ≤ x ∧ x ≤ 4 * k + 1)) (decide ¬(4 * k - 1 ≤ (x + 1) ∧ (x + 1) ≤ 4 * k + 1)) = decide (x = 4 * k + 2 ∨ x = 4 * k)) ∧
      (∀ x, ruleOut 41 (decide ((x - 1) = 4 * k + 2 ∨ (x - 1) = 4 * k)) (decide (x = 4 * k + 2 ∨ x = 4 * k)) (decide ((x + 1) = 4 * k + 2 ∨ (x + 1) = 4 * k)) = decide ¬(x = 4 * k + 3 ∨ x = 4 * k + 2 ∨ x = 4 * k ∨ x = 4 * k - 1)) ∧ ∀ x, ruleOut 41 (decide ¬((x - 1) = 4 * k + 3 ∨ (x - 1) = 4 * k + 2 ∨ (x - 1) = 4 * k ∨ (x - 1) = 4 * k - 1)) (decide ¬(x = 4 * k + 3 ∨ x = 4 * k + 2 ∨ x = 4 * k ∨ x = 4 * k - 1)) (decide ¬((x + 1) = 4 * k + 3 ∨ (x + 1) = 4 * k + 2 ∨ (x + 1) = 4 * k ∨ (x + 1) = 4 * k - 1)) = decide (x = 4 * (k + 1)) := fun k => by
    refine ⟨fun x => ?_, fun x => ?_, fun x => ?_, fun x => ?_⟩ <;> rcases (by omega : x < 4 * k - 3 ∨ x = 4 * k - 3 ∨ x = 4 * k - 2 ∨ x = 4 * k - 1 ∨ x = 4 * k ∨ x = 4 * k + 1 ∨ x = 4 * k + 2 ∨ x = 4 * k + 3 ∨ x = 4 * k + 4 ∨ x = 4 * k + 5 ∨ 4 * k + 5 < x) with h|h|h|h|h|h|h|h|h|h|h <;>
      first | omega | (simp (disch := omega) only [ruleOut, decide_eq_true, decide_eq_false] <;> decide)
  have so : ∀ k : ℕ, cell 41 (4 * k) = (fun x => decide (x = 4 * (k : ℤ))) ∧ cell 41 (4 * k + 1) = (fun x => decide ¬(4 * (k : ℤ) - 1 ≤ x ∧ x ≤ 4 * (k : ℤ) + 1)) ∧
      cell 41 (4 * k + 2) = (fun x => decide (x = 4 * (k : ℤ) + 2 ∨ x = 4 * (k : ℤ))) ∧ cell 41 (4 * k + 3) = (fun x => decide ¬(x = 4 * (k : ℤ) + 3 ∨ x = 4 * (k : ℤ) + 2 ∨ x = 4 * (k : ℤ) ∨ x = 4 * (k : ℤ) - 1)) := by
    intro k; induction k with
    | zero =>
      have h : cell 41 (4 * 0) = (fun x => decide (x = 4 * ((0 : ℕ) : ℤ))) := by funext x; show decide (x = 0) = _; simp
      have h1 := (U _ _ h).trans (funext (T _).1); have h2 := (U _ _ h1).trans (funext (T _).2.1)
      exact ⟨h, h1, h2, (U _ _ h2).trans (funext (T _).2.2.1)⟩
    | succ k ih =>
      have h : cell 41 (4 * (k + 1)) = (fun x => decide (x = 4 * ((k + 1 : ℕ) : ℤ))) := (U _ _ ih.2.2.2).trans (by rw [funext (T _).2.2.2]; push_cast; rfl)
      have h1 := (U _ _ h).trans (funext (T _).1); have h2 := (U _ _ h1).trans (funext (T _).2.1)
      exact ⟨h, h1, h2, (U _ _ h2).trans (funext (T _).2.2.1)⟩
  have K : ∀ (t : ℕ) (f g : ℕ → ℕ), (∀ i, i < 2 * t + 1 → (if cell 41 t ((i : ℤ) - t) then 1 else 0) + f i = g i) →
      onCount 41 t + ∑ i ∈ range (2 * t + 1), f i = ∑ i ∈ range (2 * t + 1), g i := fun t f g h => by
    rw [onCount, ← sum_add_distrib]; exact sum_congr rfl fun i hi => h i (mem_range.1 hi)
  have v : ∀ k : ℕ, (a (4 * k) : ℚ) = 1 ∧ (a (4 * k + 1) : ℚ) = 8 * k ∧ (a (4 * k + 2) : ℚ) = 2 ∧ (a (4 * k + 3) : ℚ) = 8 * k + 3 := fun k => by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [a, Int.cast_natCast]
    · have := K _ (fun _ => 0) (fun i => (if i = 8 * k then 1 else 0)) fun i hi => by rw [(so k).1]; simp only [decide_eq_true_eq]; split_ifs <;> omega
      simp (disch := omega) only [sum_add_distrib, sum_ite_eq', mem_range, if_pos, sum_const, card_range, smul_eq_mul, mul_one, sum_const_zero, add_zero] at this; exact_mod_cast this
    · have := K _ (fun i => (if i = 8 * k then 1 else 0) + (if i = 8 * k + 1 then 1 else 0) + (if i = 8 * k + 2 then 1 else 0)) (fun _ => 1) fun i hi => by rw [(so k).2.1]; simp only [decide_eq_true_eq]; split_ifs <;> omega
      simp (disch := omega) only [sum_add_distrib, sum_ite_eq', mem_range, if_pos, sum_const, card_range, smul_eq_mul, mul_one, sum_const_zero, add_zero] at this; rw [show onCount 41 (4 * k + 1) = 8 * k by omega]; push_cast; ring
    · have := K _ (fun _ => 0) (fun i => (if i = 8 * k + 4 then 1 else 0) + (if i = 8 * k + 2 then 1 else 0)) fun i hi => by rw [(so k).2.2.1]; simp only [decide_eq_true_eq]; split_ifs <;> omega
      simp (disch := omega) only [sum_add_distrib, sum_ite_eq', mem_range, if_pos, sum_const, card_range, smul_eq_mul, mul_one, sum_const_zero, add_zero] at this; exact_mod_cast this
    · have := K _ (fun i => (if i = 8 * k + 6 then 1 else 0) + (if i = 8 * k + 5 then 1 else 0) + (if i = 8 * k + 3 then 1 else 0) + (if i = 8 * k + 2 then 1 else 0)) (fun _ => 1) fun i hi => by rw [(so k).2.2.2]; simp only [decide_eq_true_eq]; split_ifs <;> omega
      simp (disch := omega) only [sum_add_distrib, sum_ite_eq', mem_range, if_pos, sum_const, card_range, smul_eq_mul, mul_one, sum_const_zero, add_zero] at this; rw [show onCount 41 (4 * k + 3) = 8 * k + 3 by omega]; push_cast; ring
  have rq : ∀ n, 6 ≤ n → (a n : ℚ) = a (n - 2) + a (n - 4) - a (n - 6) := fun n hn => by
    obtain ⟨k, rfl | rfl | rfl | rfl⟩ : ∃ k, n = 4 * (k + 1) + 2 ∨ n = 4 * (k + 1) + 3 ∨ n = 4 * (k + 2) ∨ n = 4 * (k + 2) + 1 :=
      ⟨(n - 6) / 4, by omega⟩
    · rw [show 4 * (k + 1) + 2 - 2 = 4 * (k + 1) by omega, show 4 * (k + 1) + 2 - 4 = 4 * k + 2 by omega,
        show 4 * (k + 1) + 2 - 6 = 4 * k by omega, (v _).1, (v _).1, (v _).2.2.1, (v _).2.2.1]; norm_num
    · rw [show 4 * (k + 1) + 3 - 2 = 4 * (k + 1) + 1 by omega, show 4 * (k + 1) + 3 - 4 = 4 * k + 3 by omega,
        show 4 * (k + 1) + 3 - 6 = 4 * k + 1 by omega, (v _).2.1, (v _).2.1, (v _).2.2.2, (v _).2.2.2]; push_cast; ring
    · rw [show 4 * (k + 2) - 2 = 4 * (k + 1) + 2 by omega, show 4 * (k + 2) - 4 = 4 * (k + 1) by omega,
        show 4 * (k + 2) - 6 = 4 * k + 2 by omega, (v _).1, (v _).1, (v _).2.2.1, (v _).2.2.1]; norm_num
    · rw [show 4 * (k + 2) + 1 - 2 = 4 * (k + 1) + 3 by omega, show 4 * (k + 2) + 1 - 4 = 4 * (k + 1) + 1 by omega,
        show 4 * (k + 2) + 1 - 6 = 4 * k + 3 by omega, (v _).2.1, (v _).2.1, (v _).2.2.2, (v _).2.2.2]; push_cast; ring
  refine ⟨rq, ?_⟩
  have v0 := v 0; have v1 := v 1
  generalize hg : (fun n => (a n : ℚ)) = g
  have hr : ∀ k, g (k + 6) = g (k + 4) + g (k + 2) - g k := fun k => by subst hg; exact rq (k + 6) (by omega)
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ : g 0 = 1 ∧ g 1 = 0 ∧ g 2 = 2 ∧ g 3 = 3 ∧ g 4 = 1 ∧ g 5 = 8 := by
    subst hg; exact ⟨v0.1, v0.2.1.trans (by norm_num), v0.2.2.1, v0.2.2.2.trans (by norm_num), v1.1, v1.2.1.trans (by norm_num)⟩
  have e : ∀ (c:ℕ) [c.AtLeastTwo] k (p : ℚ⟦X⟧), coeff k (OfNat.ofNat c * p) = OfNat.ofNat c * coeff k p :=
    fun c _ k p => by rw [← map_ofNat C, coeff_C_mul]
  ext k
  rw [show ∀ g : ℚ⟦X⟧, g * ((1 - X) ^ 2 * (1 + X) ^ 2 * (1 + X ^ 2)) = g - g * X ^ 2 - g * X ^ 4 + g * X ^ 6 by intro; ring]
  rcases k with _|_|_|_|_|_|k <;> simp [e, coeff_mul_X_pow', coeff_X_pow, coeff_X, coeff_one, h0, h1, h2, h3, h4, h5, hr, -coeff_zero_eq_constantCoeff] <;> norm_num
  ring
