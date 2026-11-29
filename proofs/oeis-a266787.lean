import OMAStatements.S_oeis_a266787

open OMA.S_oeis_a266787 Finset PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a266787.main := by
  have U : ∀ t f, state t = f → state (t + 1) = fun i => rule (f (i - 1)) (f i) (f (i + 1)) := fun t f h => by subst h; rfl
  have s1 : state 1 = fun x => decide ¬(x = -1) := (U _ (fun x => decide (x = 0)) rfl).trans (by funext x; rcases (by omega : x < -4 ∨ x = -4 ∨ x = -3 ∨ x = -2 ∨ x = -1 ∨ x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ 3 < x) with h|h|h|h|h|h|h|h|h|h <;> simp (disch := omega) only [rule, decide_eq_true, decide_eq_false] <;> decide)
  have s2 : state 2 = fun x => decide (-1 ≤ x ∧ x ≤ 0) := (U _ _ s1).trans (by funext x; rcases (by omega : x < -4 ∨ x = -4 ∨ x = -3 ∨ x = -2 ∨ x = -1 ∨ x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ 3 < x) with h|h|h|h|h|h|h|h|h|h <;> simp (disch := omega) only [rule, decide_eq_true, decide_eq_false] <;> decide)
  have s3 : state 3 = fun x => decide ¬(x = -2 ∨ x = 0) := (U _ _ s2).trans (by funext x; rcases (by omega : x < -4 ∨ x = -4 ∨ x = -3 ∨ x = -2 ∨ x = -1 ∨ x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ 3 < x) with h|h|h|h|h|h|h|h|h|h <;> simp (disch := omega) only [rule, decide_eq_true, decide_eq_false] <;> decide)
  have s4 : state 4 = fun x => decide (-2 ≤ x ∧ x ≤ 1) := (U _ _ s3).trans (by funext x; rcases (by omega : x < -4 ∨ x = -4 ∨ x = -3 ∨ x = -2 ∨ x = -1 ∨ x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ 3 < x) with h|h|h|h|h|h|h|h|h|h <;> simp (disch := omega) only [rule, decide_eq_true, decide_eq_false] <;> decide)
  have s5 : state (2 * 0 + 5) = fun x => decide ¬(x = -((0 : ℕ) : ℤ) - 3 ∨ (-((0 : ℕ) : ℤ) - 1 ≤ x ∧ x ≤ -((0 : ℕ) : ℤ) + 1)) := (U _ _ s4).trans (by funext x; rcases (by omega : x < -4 ∨ x = -4 ∨ x = -3 ∨ x = -2 ∨ x = -1 ∨ x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ 3 < x) with h|h|h|h|h|h|h|h|h|h <;> simp (disch := omega) only [rule, decide_eq_true, decide_eq_false] <;> decide)
  have T : ∀ j : ℤ, 0 ≤ j → (∀ x, rule (decide ¬((x - 1) = -j - 3 ∨ (-j - 1 ≤ (x - 1) ∧ (x - 1) ≤ -j + 1))) (decide ¬(x = -j - 3 ∨ (-j - 1 ≤ x ∧ x ≤ -j + 1))) (decide ¬((x + 1) = -j - 3 ∨ (-j - 1 ≤ (x + 1) ∧ (x + 1) ≤ -j + 1))) = decide (-j - 3 ≤ x ∧ x ≤ -j ∨ x = -j + 2)) ∧ ∀ x, rule (decide (-j - 3 ≤ (x - 1) ∧ (x - 1) ≤ -j ∨ (x - 1) = -j + 2)) (decide (-j - 3 ≤ x ∧ x ≤ -j ∨ x = -j + 2)) (decide (-j - 3 ≤ (x + 1) ∧ (x + 1) ≤ -j ∨ (x + 1) = -j + 2)) = decide ¬(x = -(j + 1) - 3 ∨ (-(j + 1) - 1 ≤ x ∧ x ≤ -(j + 1) + 1)) := fun j hj => by
    refine ⟨fun x => ?_, fun x => ?_⟩ <;>
    rcases (by omega : x < -j - 5 ∨ x = -j - 5 ∨ x = -j - 4 ∨ x = -j - 3 ∨ x = -j - 2 ∨ x = -j - 1 ∨ x = -j  ∨ x = -j + 1 ∨ x = -j + 2 ∨ x = -j + 3 ∨ -j + 3 < x) with h|h|h|h|h|h|h|h|h|h|h <;> first | omega | (simp (disch := omega) only [rule, decide_eq_true, decide_eq_false] <;> decide)
  have F : ∀ j : ℕ, (state (2 * j + 5) = fun x => decide ¬(x = -(j : ℤ) - 3 ∨ (-(j : ℤ) - 1 ≤ x ∧ x ≤ -(j : ℤ) + 1))) ∧ state (2 * j + 6) = fun x => decide (-(j : ℤ) - 3 ≤ x ∧ x ≤ -(j : ℤ) ∨ x = -(j : ℤ) + 2) := by
    intro j; induction j with
    | zero => exact ⟨s5, (U _ _ s5).trans (funext (T 0 le_rfl).1)⟩
    | succ j ih =>
      have h : state (2 * (j + 1) + 5) = _ := (U _ _ ih.2).trans (funext (T j (by omega)).2)
      exact ⟨by rw [h]; push_cast; rfl, (U _ _ h).trans (funext fun x => by push_cast; exact (T (j + 1) (by omega)).1 x)⟩
  have K : ∀ (n : ℕ) (f : ℕ → ℚ), (∀ k : ℕ, k < 2 * n + 1 → (if state n ((k : ℤ) - n) then (10 : ℚ) ^ (2 * n - k) else 0) = f k) →
      (a n : ℚ) = ∑ k ∈ range (2 * n + 1), f k := fun n f h => by rw [a]; push_cast; exact sum_congr rfl fun k hk => h k (mem_range.1 hk)
  have v : ∀ j : ℕ, (a (2 * (j + 3)) : ℚ) = 111101 * 10 ^ (3 * j + 4) ∧ (a (2 * (j + 2) + 1) : ℚ) = (10 ^ (4 * j + 11) - 1) / 9 - 10111 * 10 ^ (3 * j + 4) := fun j => by
    constructor
    · rw [show 2 * (j + 3) = 2 * j + 6 by ring, K _ (fun k => (if k = j + 3 then (10 : ℚ) ^ (3 * j + 9) else 0) + (if k = j + 4 then 10 ^ (3 * j + 8) else 0) +
        (if k = j + 5 then 10 ^ (3 * j + 7) else 0) + (if k = j + 6 then 10 ^ (3 * j + 6) else 0) + if k = j + 8 then 10 ^ (3 * j + 4) else 0)]
      · simp (disch := omega) only [sum_add_distrib, sum_ite_eq', mem_range, if_pos]; ring
      intro k hk; simp only [(F j).2, decide_eq_true_eq]
      split_ifs <;> (try simp only [add_zero, zero_add]) <;> first | omega | rfl | (congr 1; omega)
    · rw [show 2 * (j + 2) + 1 = 2 * j + 5 by ring, K _ (fun k => (10 : ℚ) ^ (2 * (2 * j + 5) - k) - ((if k = j + 2 then (10 : ℚ) ^ (3 * j + 8) else 0) +
        (if k = j + 4 then 10 ^ (3 * j + 6) else 0) + (if k = j + 5 then 10 ^ (3 * j + 5) else 0) + if k = j + 6 then 10 ^ (3 * j + 4) else 0))]
      · simp (disch := omega) only [sum_sub_distrib, sum_add_distrib, sum_ite_eq', mem_range, if_pos]
        rw [← sum_range_reflect, sum_congr rfl fun k hk => by rw [show 2 * (2 * j + 5) - (2 * (2 * j + 5) + 1 - 1 - k) = k by simp at hk; omega],
          geom_sum_eq (by norm_num)]
        ring
      intro k hk; simp only [(F j).1, decide_eq_true_eq]
      split_ifs <;> (try simp only [add_zero, zero_add, sub_zero]) <;> first | omega | rfl | (congr 1; omega) | (rw [eq_comm, sub_eq_zero]; congr 1; omega)
  have rq : ∀ n, 10 < n → (a n : ℚ) = 11001 * a (n - 2) - 10011000 * a (n - 4) + 10000000 * a (n - 6) := fun n hn => by
    obtain ⟨j, rfl | rfl⟩ : ∃ j, n = 2 * (j + 3 + 3) ∨ n = 2 * (j + 3 + 2) + 1 := ⟨(n - 11) / 2, by omega⟩
    · rw [show 2 * (j + 3 + 3) - 2 = 2 * (j + 2 + 3) by omega, show 2 * (j + 3 + 3) - 4 = 2 * (j + 1 + 3) by omega,
        show 2 * (j + 3 + 3) - 6 = 2 * (j + 3) by omega, (v _).1, (v _).1, (v _).1, (v _).1]; ring
    · rw [show 2 * (j + 3 + 2) + 1 - 2 = 2 * (j + 2 + 2) + 1 by omega, show 2 * (j + 3 + 2) + 1 - 4 = 2 * (j + 1 + 2) + 1 by omega,
        show 2 * (j + 3 + 2) + 1 - 6 = 2 * (j + 2) + 1 by omega, (v _).2, (v _).2, (v _).2, (v _).2]; ring
  refine ⟨fun n hn => by exact_mod_cast rq n hn, ?_⟩
  rw [PowerSeries.eq_mul_inv_iff_mul_eq (by simp)]
  obtain ⟨h0, h1, h2, h3, h4⟩ : a 0 = 1 ∧ a 1 = 11 ∧ a 2 = 1100 ∧ a 3 = 1010111 ∧ a 4 = 1111000 := by decide +kernel
  have v0 := v 0; have v1 := v 1; have v2 := v 2
  generalize hg : (fun n => (a n : ℚ)) = g
  have hr : ∀ k, g (k + 11) = 11001 * g (k + 9) - 10011000 * g (k + 7) + 10000000 * g (k + 5) := fun k => by
    subst hg; exact rq (k + 11) (by omega)
  obtain ⟨g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10⟩ : g 0 = 1 ∧ g 1 = 11 ∧ g 2 = 1100 ∧ g 3 = 1010111 ∧ g 4 = 1111000 ∧
      g 5 = 11010001111 ∧ g 6 = 1111010000 ∧ g 7 = 111010001111111 ∧ g 8 = 1111010000000 ∧ g 9 = 1111010001111111111 ∧ g 10 = 1111010000000000 := by
    subst hg; exact ⟨by simp [h0], by simp [h1], by simp [h2], by simp [h3], by simp [h4], v0.2.trans (by norm_num), v0.1.trans (by norm_num),
      v1.2.trans (by norm_num), v1.1.trans (by norm_num), v2.2.trans (by norm_num), v2.1.trans (by norm_num)⟩
  have e : ∀ (c:ℕ) [c.AtLeastTwo] k (p : ℚ⟦X⟧), coeff k (OfNat.ofNat c * p) = OfNat.ofNat c * coeff k p :=
    fun c _ k p => by rw [← map_ofNat C, coeff_C_mul]
  ext k
  rw [show ∀ g : ℚ⟦X⟧, g * ((1 - X) * (1 + X) * (1 - 100 * X) * (1 + 100 * X) * (1 - 1000 * X ^ 2)) =
    g - 11001 * (g * X ^ 2) + 10011000 * (g * X ^ 4) - 10000000 * (g * X ^ 6) by intro; ring]
  rcases k with _|_|_|_|_|_|_|_|_|_|_|k <;> simp [e, coeff_mul_X_pow', coeff_X_pow, coeff_X, g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, hr, -coeff_zero_eq_constantCoeff] <;> norm_num
  ring
