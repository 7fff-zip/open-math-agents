import OMAStatements.S_oeis_a269876

set_option maxHeartbeats 0 in
open OMA.S_oeis_a269876 Finset PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a269876.main := by
  have T : ∀ s : ℤ, (0 ≤ s → ∀ f : ℤ → ℤ → Bool, (∀ i j, f i j = decide (-s ≤ i ∧ i ≤ s ∧ -s ≤ j ∧ j ≤ s ∧ (i + j) % 2 = 0)) →
        ∀ i j, rule 43 (f i j) ((f (i - 1) j).toNat + (f (i + 1) j).toNat + (f i (j - 1)).toNat + (f i (j + 1)).toNat) = !decide (-(s + 1) ≤ i ∧ i ≤ s + 1 ∧ -(s + 1) ≤ j ∧ j ≤ s + 1 ∧ (i + j) % 2 = 1)) ∧
      (0 < s → ∀ f : ℤ → ℤ → Bool, (∀ i j, f i j = !decide (-s ≤ i ∧ i ≤ s ∧ -s ≤ j ∧ j ≤ s ∧ (i + j) % 2 = 1)) →
        ∀ i j, rule 43 (f i j) ((f (i - 1) j).toNat + (f (i + 1) j).toNat + (f i (j - 1)).toNat + (f i (j + 1)).toNat) = decide (-s ≤ i ∧ i ≤ s ∧ -s ≤ j ∧ j ≤ s ∧ (i + j) % 2 = 0)) := fun r => by
    refine ⟨?_, ?_⟩ <;> intro hr f h i j <;> simp only [h] <;>
    rcases (by omega : i < -r - 1 ∨ i = -r - 1 ∨ i = -r ∨ -r < i ∧ i < r ∨ i = r ∨ i = r + 1 ∨ r + 1 < i) with hi|hi|hi|hi|hi|hi|hi <;>
    rcases (by omega : j < -r - 1 ∨ j = -r - 1 ∨ j = -r ∨ -r < j ∧ j < r ∨ j = r ∨ j = r + 1 ∨ r + 1 < j) with hj|hj|hj|hj|hj|hj|hj <;>
    rcases Int.emod_two_eq_zero_or_one (i + j) with hp|hp <;>
    simp (disch := omega) only [decide_eq_true, decide_eq_false] <;> decide
  have S : ∀ m : ℕ, (∀ i j, grid 43 (2 * m) i j = decide (-(m:ℤ) ≤ i ∧ i ≤ m ∧ -(m:ℤ) ≤ j ∧ j ≤ m ∧ (i + j) % 2 = 0)) ∧
      ∀ i j, grid 43 (2 * m + 1) i j = !decide (-((m:ℤ) + 1) ≤ i ∧ i ≤ m + 1 ∧ -((m:ℤ) + 1) ≤ j ∧ j ≤ m + 1 ∧ (i + j) % 2 = 1) := by
    intro m; induction m with
    | zero =>
      have h : ∀ i j, grid 43 (2 * 0) i j = decide (-((0:ℕ):ℤ) ≤ i ∧ i ≤ (0:ℕ) ∧ -((0:ℕ):ℤ) ≤ j ∧ j ≤ (0:ℕ) ∧ (i + j) % 2 = 0) :=
        fun i j => by simp only [grid, decide_eq_decide]; omega
      exact ⟨h, (T _).1 (by omega) _ h⟩
    | succ m ih =>
      have h := (T (m + 1)).2 (by omega) _ ih.2
      exact ⟨fun i j => by push_cast; exact h i j, fun i j => by push_cast; exact (T _).1 (by omega) _ h i j⟩
  have Q : ∀ N a r : ℕ, ∀ σ : ℚ, a + 2 * r + 1 ≤ N → ∑ x ∈ range N, ∑ y ∈ range N, (if x ∈ Ico a (a + (2 * r + 1)) then
      if y ∈ Ico a (a + (2 * r + 1)) then (1 + σ * (-1) ^ (x + y)) / 2 else 0 else 0) = ((2 * r + 1) ^ 2 + σ) / 2 := by
    intro N a r σ h
    simp only [sum_ite_irrel, sum_const_zero, sum_ite_mem, inter_eq_right.2 (fun x hx => by simp at hx ⊢; omega : Ico a (a + (2 * r + 1)) ⊆ range N),
      sum_Ico_eq_sum_range, add_tsub_cancel_left]
    simp [pow_add, add_div, mul_div_assoc, sum_add_distrib, ← mul_sum, ← sum_mul, ← sum_div, neg_one_geom_sum]
    linear_combination σ / 2 * (pow_add (-1 : ℚ) a a ▸ Even.neg_one_pow ⟨a, rfl⟩ : (-1 : ℚ) ^ a * (-1) ^ a = 1)
  have ev : ∀ m : ℕ, (a (2 * m) : ℚ) = 2 * m ^ 2 + 2 * m + 1 := fun m => by
    rw [a, card_filter, sum_product]; push_cast
    refine (sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_).trans ((Q _ m m 1 (by omega)).trans (by ring))
    rw [(S m).1]
    rcases Nat.even_or_odd (x + y) with ⟨k, hk⟩ | ⟨k, hk⟩ <;>
      simp only [hk, (Even.neg_one_pow ⟨k, rfl⟩ : (-1:ℚ) ^ (k + k) = 1), (Odd.neg_one_pow ⟨k, rfl⟩ : (-1:ℚ) ^ (2 * k + 1) = -1),
        decide_eq_true_eq, mem_Ico] <;> split_ifs <;> norm_num <;> omega
  have od : ∀ m : ℕ, (a (2 * m + 1) : ℚ) = 14 * m ^ 2 + 18 * m + 5 := fun m => by
    have : ∑ x ∈ range (2 * (2 * m + 1) + 1), ∑ y ∈ range (2 * (2 * m + 1) + 1), (1 - if x ∈ Ico m (m + (2 * (m + 1) + 1)) then
        if y ∈ Ico m (m + (2 * (m + 1) + 1)) then (1 + -1 * (-1) ^ (x + y)) / 2 else 0 else 0) = (14 * m ^ 2 + 18 * m + 5 : ℚ) := by
      rw [sum_congr rfl fun x _ => sum_sub_distrib .., sum_sub_distrib, Q _ m (m + 1) (-1) (by omega)]; simp; ring
    rw [a, card_filter, sum_product, ← this]; push_cast
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    rw [(S m).2]
    rcases Nat.even_or_odd (x + y) with ⟨k, hk⟩ | ⟨k, hk⟩ <;>
      simp only [hk, (Even.neg_one_pow ⟨k, rfl⟩ : (-1:ℚ) ^ (k + k) = 1), (Odd.neg_one_pow ⟨k, rfl⟩ : (-1:ℚ) ^ (2 * k + 1) = -1),
        Bool.not_eq_true', decide_eq_false_iff_not, mem_Ico] <;> split_ifs <;> norm_num <;> omega
  have e : ∀ k : ℕ, (a (2 * k) : ℤ) = 2 * k ^ 2 + 2 * k + 1 ∧ (a (2 * k + 1) : ℤ) = 14 * k ^ 2 + 18 * k + 5 :=
    fun k => ⟨by exact_mod_cast ev k, by exact_mod_cast od k⟩
  have rq : ∀ n, (a (n + 6) : ℤ) = 3 * a (n + 4) - 3 * a (n + 2) + a n := fun n => by
    obtain ⟨k, rfl | rfl⟩ : ∃ k, n = 2 * k ∨ n = 2 * k + 1 := ⟨n / 2, by omega⟩
    · rw [show 2 * k + 6 = 2 * (k + 3) by ring, show 2 * k + 4 = 2 * (k + 2) by ring, show 2 * k + 2 = 2 * (k + 1) by ring, (e _).1, (e _).1, (e _).1, (e _).1]; push_cast; ring
    · rw [show 2 * k + 1 + 6 = 2 * (k + 3) + 1 by ring, show 2 * k + 1 + 4 = 2 * (k + 2) + 1 by ring, show 2 * k + 1 + 2 = 2 * (k + 1) + 1 by ring, (e _).2, (e _).2, (e _).2, (e _).2]; push_cast; ring
  refine ⟨fun n => ?_, fun n h => ?_, fun n h => ?_, fun n h => ?_, ?_⟩
  rotate_left 3
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 6 := ⟨n - 6, by omega⟩
    simp only [show k + 6 - 2 = k + 4 by omega, show k + 6 - 4 = k + 2 by omega, show k + 6 - 6 = k by omega]; exact rq k
  · generalize hg : (fun n => (a n : ℤ)) = g
    have hr : ∀ k, g (k + 6) = 3 * g (k + 4) - 3 * g (k + 2) + g k := fun k => by subst hg; exact rq k
    obtain ⟨h0, h1⟩ := e 0; obtain ⟨h2, h3⟩ := e 1; obtain ⟨h4, h5⟩ := e 2
    norm_num at h0 h1 h2 h3 h4 h5
    have c : ∀ (c:ℕ) [c.AtLeastTwo] k (p : ℤ⟦X⟧), coeff k (OfNat.ofNat c * p) = OfNat.ofNat c * coeff k p :=
      fun c _ k p => by rw [← map_ofNat C, coeff_C_mul]
    ext k
    rw [show ∀ g : ℤ⟦X⟧, g * ((1 - X) ^ 3 * (1 + X) ^ 3) = g - 3 * (g * X ^ 2) + 3 * (g * X ^ 4) - g * X ^ 6 by intro; ring]
    subst hg
    rcases k with _|_|_|_|_|_|k <;> simp [c, coeff_mul_X_pow', coeff_X_pow, coeff_X, h0, h1, h2, h3, h4, h5, -coeff_zero_eq_constantCoeff]
    all_goals simp [hr]; ring
  all_goals obtain ⟨k, rfl | rfl⟩ : ∃ k, n = 2 * k ∨ n = 2 * k + 1 := ⟨n / 2, by omega⟩ <;> simp [(e k).1, (e k).2, pow_succ, pow_mul] <;> ring_nf <;> omega
