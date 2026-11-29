import OMAStatements.S_oeis_a267531

open OMA.S_oeis_a267531 Finset PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a267531.main := by
  have U : ∀ t f, state t = f → state (t + 1) = fun i => rule (f (i - 1)) (f i) (f (i + 1)) := fun t f h => by subst h; rfl
  have s1 : state 1 = fun x => decide ¬(x = 1 ∨ x = -1) := (U 0 (fun x => decide (x = 0)) rfl).trans (by
    funext x; rcases (by omega : x < -1 ∨ x = -1 ∨ x = 0 ∨ x = 1 ∨ 1 < x) with h|h|h|h|h <;>
      simp (disch := omega) only [rule, decide_eq_true, decide_eq_false] <;> decide)
  have F : ∀ m : ℕ, state (2 * m + 2) = (fun x : ℤ => decide ¬(x = 1 ∨ (-(2 * (m : ℤ) + 2) ≤ x ∧ x ≤ -1 ∧ (x % 2 = 1 ∨ x = -2 * m - 2)))) ∧
      state (2 * m + 3) = fun x : ℤ => decide ¬(x = 1 ∨ (-(2 * (m : ℤ) + 3) ≤ x ∧ x ≤ -1 ∧ (x % 2 = 1 ∨ x = -2 * m - 2))) := by
    have T : ∀ m : ℤ, 0 ≤ m → (∀ x, rule (decide ¬((x - 1) = 1 ∨ (-(2 * m + 2) ≤ (x - 1) ∧ (x - 1) ≤ -1 ∧ ((x - 1) % 2 = 1 ∨ (x - 1) = -2 * m - 2)))) (decide ¬(x = 1 ∨ (-(2 * m + 2) ≤ x ∧ x ≤ -1 ∧ (x % 2 = 1 ∨ x = -2 * m - 2)))) (decide ¬((x + 1) = 1 ∨ (-(2 * m + 2) ≤ (x + 1) ∧ (x + 1) ≤ -1 ∧ ((x + 1) % 2 = 1 ∨ (x + 1) = -2 * m - 2)))) = decide ¬(x = 1 ∨ (-(2 * m + 3) ≤ x ∧ x ≤ -1 ∧ (x % 2 = 1 ∨ x = -2 * m - 2)))) ∧
        ∀ x, rule (decide ¬((x - 1) = 1 ∨ (-(2 * m + 3) ≤ (x - 1) ∧ (x - 1) ≤ -1 ∧ ((x - 1) % 2 = 1 ∨ (x - 1) = -2 * m - 2)))) (decide ¬(x = 1 ∨ (-(2 * m + 3) ≤ x ∧ x ≤ -1 ∧ (x % 2 = 1 ∨ x = -2 * m - 2)))) (decide ¬((x + 1) = 1 ∨ (-(2 * m + 3) ≤ (x + 1) ∧ (x + 1) ≤ -1 ∧ ((x + 1) % 2 = 1 ∨ (x + 1) = -2 * m - 2)))) = decide ¬(x = 1 ∨ (-(2 * (m + 1) + 2) ≤ x ∧ x ≤ -1 ∧ (x % 2 = 1 ∨ x = -2 * (m + 1) - 2))) := fun m hm => by
      refine ⟨fun x => ?_, fun x => ?_⟩ <;>
      rcases (by omega : x < -2 * m - 4 ∨ x = -2 * m - 4 ∨ x = -2 * m - 3 ∨ x = -2 * m - 2 ∨ x = -2 * m - 1 ∨ (-2 * m - 1 < x ∧ x < -1) ∨ x = -1 ∨ x = 0 ∨ x = 1 ∨ x = 2 ∨ 2 < x) with h|h|h|h|h|h|h|h|h|h|h <;>
      rcases Int.emod_two_eq_zero_or_one x with g|g <;> rcases (by omega : m = 0 ∨ 1 ≤ m) with e|e <;> first | omega | (simp (disch := omega) only [rule, decide_eq_true, decide_eq_false] <;> decide)
    intro m; induction m with
    | zero =>
      have h : state (2 * 0 + 2) = fun x : ℤ => decide ¬(x = 1 ∨ (-(2 * ((0 : ℕ) : ℤ) + 2) ≤ x ∧ x ≤ -1 ∧ (x % 2 = 1 ∨ x = -2 * ((0 : ℕ) : ℤ) - 2))) := (U 1 _ s1).trans (by
        funext x; rcases (by omega : x < -3 ∨ x = -3 ∨ x = -2 ∨ x = -1 ∨ x = 0 ∨ x = 1 ∨ x = 2 ∨ 2 < x) with h|h|h|h|h|h|h|h <;>
          simp (disch := omega) only [rule, decide_eq_true, decide_eq_false] <;> decide)
      exact ⟨h, (U _ _ h).trans (funext (T 0 le_rfl).1)⟩
    | succ m ih =>
      have h : state (2 * (m + 1) + 2) = _ := (U _ _ ih.2).trans (funext (T m (by omega)).2)
      exact ⟨by rw [h]; push_cast; rfl, (U _ _ h).trans (funext fun x => by push_cast; exact (T (m + 1) (by omega)).1 x)⟩
  have Pc : ∀ N, ∑ k ∈ range N, k % 2 = N / 2 ∧ ∑ k ∈ range N, (k + 1) % 2 = (N + 1) / 2 := fun N => by
    induction N with
    | zero => simp
    | succ N ih => simp only [sum_range_succ, ih.1, ih.2]; omega
  have Cn : ∀ t, 2 ≤ t → ∑ k ∈ range (2 * t + 1), (if state t ((k : ℤ) - t) then 0 else 1) = (t + 5) / 2 := fun t ht => by
    obtain ⟨m, rfl | rfl⟩ : ∃ m, t = 2 * m + 2 ∨ t = 2 * m + 3 := ⟨(t - 2) / 2, by omega⟩
    · rw [(F m).1, show 2 * (2 * m + 2) + 1 = 2 * m + 2 + (2 * m + 2 + 1) by ring, sum_range_add,
        sum_congr rfl (g := fun k => k % 2 + if k = 0 then 1 else 0) fun k hk => ?_,
        sum_congr (s₁ := range (2 * m + 2 + 1)) rfl (g := fun j => if j = 1 then 1 else 0) fun j hj => ?_, sum_add_distrib, sum_ite_eq', sum_ite_eq', (Pc _).1]
      · simp; omega
      all_goals clear U F Pc s1; simp only [mem_range, decide_eq_true_eq] at *; push_cast; split_ifs <;> omega
    · rw [(F m).2, show 2 * (2 * m + 3) + 1 = 2 * m + 3 + (2 * m + 3 + 1) by ring, sum_range_add,
        sum_congr rfl (g := fun k => (k + 1) % 2 + if k = 1 then 1 else 0) fun k hk => ?_,
        sum_congr (s₁ := range (2 * m + 3 + 1)) rfl (g := fun j => if j = 1 then 1 else 0) fun j hj => ?_, sum_add_distrib, sum_ite_eq', sum_ite_eq', (Pc _).2]
      · simp; omega
      all_goals clear U F Pc s1; simp only [mem_range, decide_eq_true_eq] at *; push_cast; split_ifs <;> omega
  have R : ∀ k, a (k + 2) = a (k + 1) + (k + 7) / 2 := fun k => (sum_range_succ _ _).trans (by rw [Cn _ (by omega)]; rfl)
  obtain ⟨h0, h1, h2, h3, h4⟩ : a 0 = 0 ∧ a 1 = 2 ∧ a 2 = 5 ∧ a 3 = 9 ∧ a 4 = 13 := by decide +kernel
  have rn : ∀ k, a (k + 5) + 2 * a (k + 2) = 2 * a (k + 4) + a (k + 1) := fun k => by
    have := R (k + 3); have := R (k + 2); have := R (k + 1); have := R k; simp only [Nat.add_assoc, Nat.reduceAdd] at *; omega
  refine ⟨fun n hn => ?_, ?_, fun n hn => ?_⟩
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 5 := ⟨n - 5, by omega⟩
    exact (by have := rn k; omega : (a (k + 5) : ℤ) = 2 * a (k + 4) - 2 * a (k + 2) + a (k + 1))
  swap
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    exact R k
  rw [PowerSeries.eq_mul_inv_iff_mul_eq (by simp)]
  generalize hg : (fun n => (a n : ℚ)) = g
  have hr : ∀ k, g (k + 5) = 2 * g (k + 4) - 2 * g (k + 2) + g (k + 1) := fun k => by subst hg; have := congrArg (Nat.cast (R := ℚ)) (rn k); push_cast at this; linarith
  obtain ⟨g0, g1, g2, g3, g4⟩ : g 0 = 0 ∧ g 1 = 2 ∧ g 2 = 5 ∧ g 3 = 9 ∧ g 4 = 13 := by subst hg; simp [h0, h1, h2, h3, h4]
  have e : ∀ (c:ℕ) [c.AtLeastTwo] k (p : ℚ⟦X⟧), coeff k (OfNat.ofNat c * p) = OfNat.ofNat c * coeff k p :=
    fun c _ k p => by rw [← map_ofNat C, coeff_C_mul]
  ext k
  rw [show ∀ g : ℚ⟦X⟧, g * ((1 - X) ^ 3 * (1 + X)) = g - 2 * (g * X) + 2 * (g * X ^ 3) - g * X ^ 4 by intro; ring,
    show X * (2 + X - X ^ 2 - X ^ 3) = 2 * X + X ^ 2 - X ^ 3 - (X ^ 4 : ℚ⟦X⟧) by ring]
  rcases k with _|_|_|_|_|k <;> simp [e, coeff_mul_X_pow', coeff_X_pow, coeff_X, coeff_zero_mul_X, g0, g1, g2, g3, g4, hr, -coeff_zero_eq_constantCoeff] <;> norm_num
  ring
