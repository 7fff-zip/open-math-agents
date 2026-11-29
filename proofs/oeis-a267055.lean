import OMAStatements.S_oeis_a267055

open OMA.S_oeis_a267055 Finset PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a267055.main := by
  have so : ∀ k : ℕ, state 93 (2 * k) = (fun x : ℤ => decide (-(2 * (k : ℤ)) ≤ x ∧ x ≤ 0 ∧ x % 2 = 0)) ∧
      state 93 (2 * k + 1) = fun x : ℤ => decide ¬(-(2 * (k : ℤ) + 1) ≤ x ∧ x < 0 ∧ x % 2 = 1) := by
    have s : ∀ k : ℤ, 0 ≤ k → step 93 (fun x => decide (-(2 * k) ≤ x ∧ x ≤ 0 ∧ x % 2 = 0)) = (fun x => decide ¬(-(2 * k + 1) ≤ x ∧ x < 0 ∧ x % 2 = 1)) ∧
        step 93 (fun x => decide ¬(-(2 * k + 1) ≤ x ∧ x < 0 ∧ x % 2 = 1)) = fun x => decide (-(2 * (k + 1)) ≤ x ∧ x ≤ 0 ∧ x % 2 = 0) := fun k hk => by
      constructor <;> funext x <;>
        rcases (by omega : x < -2 * k - 2 ∨ x = -2 * k - 2 ∨ x = -2 * k - 1 ∨ (-2 * k - 1 < x ∧ x < 0) ∨ x = 0 ∨ x = 1 ∨ 1 < x) with h|h|h|h|h|h|h <;>
        rcases Int.emod_two_eq_zero_or_one x with g|g <;> first | omega | (simp (disch := omega) only [step, decide_eq_true, decide_eq_false] <;> decide)
    intro k; induction k with
    | zero =>
      have : state 93 (2 * 0) = fun x : ℤ => decide (-(2 * ((0 : ℕ) : ℤ)) ≤ x ∧ x ≤ 0 ∧ x % 2 = 0) := by
        funext x; show decide (x = 0) = _; simp only [decide_eq_decide]; omega
      exact ⟨this, (congrArg (step 93) this).trans (s _ le_rfl).1⟩
    | succ k ih =>
      have : state 93 (2 * (k + 1)) = fun x : ℤ => decide (-(2 * ((k + 1 : ℕ) : ℤ)) ≤ x ∧ x ≤ 0 ∧ x % 2 = 0) :=
        (congrArg (step 93) ih.2).trans (by rw [(s _ (by omega)).2]; push_cast; rfl)
      exact ⟨this, (congrArg (step 93) this).trans (s _ (by omega)).1⟩
  have G : ∀ k : ℕ, ∑ i ∈ range (2 * k + 1), ((2 : ℚ) ^ i + (-2) ^ i) / 2 = (4 ^ (k + 1) - 1) / 3 ∧
      ∑ i ∈ range (2 * k + 1), ((2 : ℚ) ^ i - (-2) ^ i) / 2 = 2 * (4 ^ k - 1) / 3 := fun k => by
    rw [← sum_div, ← sum_div, sum_add_distrib, sum_sub_distrib, geom_sum_eq (by norm_num), geom_sum_eq (by norm_num),
      Odd.neg_pow ⟨k, rfl⟩, pow_succ, pow_mul]
    norm_num; constructor <;> ring
  have v : ∀ k : ℕ, (a (2 * k) : ℚ) = 4 ^ k * ((4 ^ (k + 1) - 1) / 3) ∧
      (a (2 * k + 1) : ℚ) = 2 ^ (2 * k + 2) - 1 + 4 ^ (k + 1) * (2 * (4 ^ k - 1) / 3) := fun k => by
    constructor
    · rw [a, rowValue, (so k).1, show 2 * (2 * k) + 1 = 2 * k + (2 * k + 1) by ring, sum_range_add,
        sum_eq_zero (s := range (2 * k)) (fun i hi => by simp only [mem_range] at hi; simp (disch := omega) only [decide_eq_false]; simp), zero_add]
      push_cast
      rw [← (G k).1, mul_sum]
      refine sum_congr rfl fun i hi => ?_
      simp only [mem_range] at hi
      rcases Nat.even_or_odd i with ⟨j, rfl⟩ | ⟨j, rfl⟩ <;> simp (disch := omega) only [decide_eq_true, decide_eq_false]
      · rw [Even.neg_pow ⟨j, rfl⟩, pow_add, pow_mul]; norm_num
      · rw [Odd.neg_pow ⟨j, rfl⟩]; simp
    · rw [a, rowValue, (so k).2, show 2 * (2 * k + 1) + 1 = 2 * k + 2 + (2 * k + 1) by ring, sum_range_add]
      push_cast
      rw [sum_congr rfl (g := fun i => (2 : ℚ) ^ i) fun i hi => by
        simp only [mem_range] at hi; simp (disch := omega) only [decide_eq_true]; simp, geom_sum_eq (by norm_num), ← (G k).2, mul_sum]
      congr 1
      · norm_num
      refine sum_congr rfl fun j hj => ?_
      simp only [mem_range] at hj
      rcases Nat.even_or_odd j with ⟨l, rfl⟩ | ⟨l, rfl⟩ <;> simp (disch := omega) only [decide_eq_true, decide_eq_false]
      · rw [Even.neg_pow ⟨l, rfl⟩]; simp
      · rw [Odd.neg_pow ⟨l, rfl⟩, pow_add, show 2 * k + 2 = 2 * (k + 1) by ring, pow_mul]; norm_num
  have rq : ∀ n, 5 < n → (a n : ℚ) = 21 * a (n - 2) - 84 * a (n - 4) + 64 * a (n - 6) := fun n hn => by
    obtain ⟨k, rfl | rfl⟩ : ∃ k, n = 2 * (k + 3) + 1 ∨ n = 2 * (k + 3) := ⟨(n - 6) / 2, by omega⟩
    · rw [show 2 * (k + 3) + 1 - 2 = 2 * (k + 2) + 1 by omega, show 2 * (k + 3) + 1 - 4 = 2 * (k + 1) + 1 by omega,
        show 2 * (k + 3) + 1 - 6 = 2 * k + 1 by omega, (v _).2, (v _).2, (v _).2, (v _).2]; ring
    · rw [show 2 * (k + 3) - 2 = 2 * (k + 2) by omega, show 2 * (k + 3) - 4 = 2 * (k + 1) by omega,
        show 2 * (k + 3) - 6 = 2 * k by omega, (v _).1, (v _).1, (v _).1, (v _).1]; ring
  refine ⟨fun n hn => by exact_mod_cast rq n hn, ?_⟩
  rw [A, PowerSeries.eq_mul_inv_iff_mul_eq (by simp)]
  generalize hg : (fun n => (a n : ℚ)) = g
  have hr : ∀ k, g (k + 6) = 21 * g (k + 4) - 84 * g (k + 2) + 64 * g k := fun k => by
    subst hg; exact rq (k + 6) (by omega)
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ : g 0 = 1 ∧ g 1 = 3 ∧ g 2 = 20 ∧ g 3 = 47 ∧ g 4 = 336 ∧ g 5 = 703 := by
    subst hg; have := v 0; have := v 1; have := v 2; norm_num at *; simp_all
  have e : ∀ (c:ℕ) [c.AtLeastTwo] k (p : ℚ⟦X⟧), coeff k (OfNat.ofNat c * p) = OfNat.ofNat c * coeff k p :=
    fun c _ k p => by rw [← map_ofNat C, coeff_C_mul]
  ext k
  rw [show ∀ g : ℚ⟦X⟧, g * ((1 - X) * (1 + X) * (1 - 2 * X) * (1 + 2 * X) * (1 - 4 * X) * (1 + 4 * X)) =
    g - 21 * (g * X ^ 2) + 84 * (g * X ^ 4) - 64 * (g * X ^ 6) by intro; ring]
  rcases k with _|_|_|_|_|_|k <;> simp [e, coeff_mul_X_pow', coeff_X_pow, coeff_X, h0, h1, h2, h3, h4, h5, hr, -coeff_zero_eq_constantCoeff] <;> norm_num
  ring
