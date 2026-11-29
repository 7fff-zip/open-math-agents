import OMAStatements.S_oeis_a266979

open OMA.S_oeis_a266979 Finset PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a266979.main := by
  have so : ∀ k : ℕ, state 79 (2 * k) = (fun x : ℤ => decide (0 ≤ x ∧ x ≤ 2 * (k : ℤ) ∧ x % 2 = 0)) ∧
      state 79 (2 * k + 1) = fun x : ℤ => decide ¬(0 < x ∧ x ≤ 2 * (k : ℤ) + 1 ∧ x % 2 = 1) := by
    have s : ∀ k : ℤ, 0 ≤ k → step 79 (fun x => decide (0 ≤ x ∧ x ≤ 2 * k ∧ x % 2 = 0)) = (fun x => decide ¬(0 < x ∧ x ≤ 2 * k + 1 ∧ x % 2 = 1)) ∧
        step 79 (fun x => decide ¬(0 < x ∧ x ≤ 2 * k + 1 ∧ x % 2 = 1)) = fun x => decide (0 ≤ x ∧ x ≤ 2 * (k + 1) ∧ x % 2 = 0) := fun k hk => by
      constructor <;> funext x <;>
        rcases (by omega : x < -1 ∨ x = -1 ∨ x = 0 ∨ (0 < x ∧ x < 2 * k + 1) ∨ x = 2 * k + 1 ∨ x = 2 * k + 2 ∨ 2 * k + 2 < x) with h|h|h|h|h|h|h <;>
        rcases Int.emod_two_eq_zero_or_one x with g|g <;> first | omega | (simp (disch := omega) only [step, decide_eq_true, decide_eq_false] <;> decide)
    intro k; induction k with
    | zero =>
      have : state 79 (2 * 0) = fun x : ℤ => decide (0 ≤ x ∧ x ≤ 2 * ((0 : ℕ) : ℤ) ∧ x % 2 = 0) := by
        funext x; show decide (x = 0) = _; simp only [decide_eq_decide]; omega
      exact ⟨this, (congrArg (step 79) this).trans (s _ le_rfl).1⟩
    | succ k ih =>
      have : state 79 (2 * (k + 1)) = fun x : ℤ => decide (0 ≤ x ∧ x ≤ 2 * ((k + 1 : ℕ) : ℤ) ∧ x % 2 = 0) :=
        (congrArg (step 79) ih.2).trans (by rw [(s _ (by omega)).2]; push_cast; rfl)
      exact ⟨this, (congrArg (step 79) this).trans (s _ (by omega)).1⟩
  have G : ∀ k : ℕ, ∑ i ∈ range (2 * k + 1), ((10 : ℚ) ^ i + (-10) ^ i) / 2 = (100 ^ (k + 1) - 1) / 99 ∧
      ∑ i ∈ range (2 * k + 1), ((10 : ℚ) ^ i - (-10) ^ i) / 2 = 10 * (100 ^ k - 1) / 99 := fun k => by
    rw [← sum_div, ← sum_div, sum_add_distrib, sum_sub_distrib, geom_sum_eq (by norm_num), geom_sum_eq (by norm_num),
      Odd.neg_pow ⟨k, rfl⟩, pow_succ, pow_mul]
    norm_num; constructor <;> ring
  have v : ∀ k : ℕ, (a (2 * k) : ℚ) = (100 ^ (k + 1) - 1) / 99 ∧ (a (2 * k + 1) : ℚ) = (10 ^ (4 * k + 3) - 1) / 9 - (100 ^ (k + 1) - 1) / 99 := fun k => by
    constructor
    · rw [a, rowDigits, (so k).1, show 2 * (2 * k) + 1 = 2 * k + 1 + 2 * k by ring, sum_range_add,
        sum_eq_zero (s := range (2 * k)) (fun i _ => by simp (disch := omega) only [decide_eq_false]; simp), add_zero]
      push_cast
      rw [← (G k).1]
      refine sum_congr rfl fun i hi => ?_
      simp only [mem_range] at hi
      rcases Nat.even_or_odd i with ⟨j, rfl⟩ | ⟨j, rfl⟩ <;> simp (disch := omega) only [decide_eq_true, decide_eq_false]
      · rw [Even.neg_pow ⟨j, rfl⟩]; simp
      · rw [Odd.neg_pow ⟨j, rfl⟩]; simp
    · rw [a, rowDigits, (so k).2, show 2 * (2 * k + 1) + 1 = 2 * k + 1 + (2 * k + 2) by ring, sum_range_add]
      push_cast
      rw [sum_congr rfl (g := fun i => ((10 : ℚ) ^ i - (-10) ^ i) / 2) fun i hi => ?_, (G k).2,
        sum_congr rfl (g := fun j => (10 : ℚ) ^ (2 * k + 1) * 10 ^ j) fun j hj => ?_, ← mul_sum, geom_sum_eq (by norm_num)]
      · rw [show (100 : ℚ) = 10 ^ 2 by norm_num, ← pow_mul, ← pow_mul]; ring
      · simp (disch := omega) only [decide_eq_true]; simp [pow_add]
      · simp only [mem_range] at hi
        rcases Nat.even_or_odd i with ⟨j, rfl⟩ | ⟨j, rfl⟩ <;> simp (disch := omega) only [decide_eq_true, decide_eq_false]
        · rw [Even.neg_pow ⟨j, rfl⟩]; simp
        · rw [Odd.neg_pow ⟨j, rfl⟩]; simp
  have rq : ∀ n, 5 < n → (a n : ℚ) = 10101 * a (n - 2) - 1010100 * a (n - 4) + 1000000 * a (n - 6) := fun n hn => by
    obtain ⟨k, rfl | rfl⟩ : ∃ k, n = 2 * (k + 3) + 1 ∨ n = 2 * (k + 3) := ⟨(n - 6) / 2, by omega⟩
    · rw [show 2 * (k + 3) + 1 - 2 = 2 * (k + 2) + 1 by omega, show 2 * (k + 3) + 1 - 4 = 2 * (k + 1) + 1 by omega,
        show 2 * (k + 3) + 1 - 6 = 2 * k + 1 by omega, (v _).2, (v _).2, (v _).2, (v _).2]; ring
    · rw [show 2 * (k + 3) - 2 = 2 * (k + 2) by omega, show 2 * (k + 3) - 4 = 2 * (k + 1) by omega,
        show 2 * (k + 3) - 6 = 2 * k by omega, (v _).1, (v _).1, (v _).1, (v _).1]; ring
  refine ⟨fun n hn => by exact_mod_cast rq n hn, ?_⟩
  rw [A, PowerSeries.eq_mul_inv_iff_mul_eq (by simp)]
  generalize hg : (fun n => (a n : ℚ)) = g
  have hr : ∀ k, g (k + 6) = 10101 * g (k + 4) - 1010100 * g (k + 2) + 1000000 * g k := fun k => by
    subst hg; exact rq (k + 6) (by omega)
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ : g 0 = 1 ∧ g 1 = 110 ∧ g 2 = 101 ∧ g 3 = 1111010 ∧ g 4 = 10101 ∧ g 5 = 11111101010 := by
    subst hg; have := v 0; have := v 1; have := v 2; norm_num at *; simp_all
  have e : ∀ (c:ℕ) [c.AtLeastTwo] k (p : ℚ⟦X⟧), coeff k (OfNat.ofNat c * p) = OfNat.ofNat c * coeff k p :=
    fun c _ k p => by rw [← map_ofNat C, coeff_C_mul]
  ext k
  rw [show ∀ g : ℚ⟦X⟧, g * ((1 - X) * (1 + X) * (1 - 10 * X) * (1 + 10 * X) * (1 - 100 * X) * (1 + 100 * X)) =
    g - 10101 * (g * X ^ 2) + 1010100 * (g * X ^ 4) - 1000000 * (g * X ^ 6) by intro; ring]
  rcases k with _|_|_|_|_|_|k <;> simp [e, coeff_mul_X_pow', coeff_X_pow, coeff_X, h0, h1, h2, h3, h4, h5, hr, -coeff_zero_eq_constantCoeff] <;> norm_num
  ring
