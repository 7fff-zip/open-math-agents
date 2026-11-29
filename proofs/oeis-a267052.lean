import OMAStatements.S_oeis_a267052

open OMA.S_oeis_a267052 Finset PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a267052.main := by
  have S : ∀ n : ℕ, state 92 n = fun x : ℤ => decide (0 ≤ x ∧ x ≤ n ∧ (x % 2 = 0 ∨ (n : ℤ) - 1 ≤ x)) := by
    intro n; induction n with
    | zero => funext x; show decide (x = 0) = _; simp only [decide_eq_decide]; omega
    | succ n ih =>
      rw [show state 92 (n + 1) = step 92 (state 92 n) from rfl, ih]; funext x; push_cast
      rcases (by omega : x < -1 ∨ x = -1 ∨ x = 0 ∨ (0 < x ∧ x < (n : ℤ) - 2) ∨ x = n - 2 ∨ x = n - 1 ∨ x = n ∨ x = n + 1 ∨ n + 1 < x) with h|h|h|h|h|h|h|h|h <;>
        rcases Int.emod_two_eq_zero_or_one x with g|g <;> rcases (by omega : (n : ℤ) = 0 ∨ n = 1 ∨ n = 2 ∨ 3 ≤ n) with e|e|e|e <;> first | omega | (simp (disch := omega) only [step, decide_eq_true, decide_eq_false] <;> decide)
  have G : ∀ k : ℕ, ∑ i ∈ range (2 * k + 1), ((2 : ℚ) ^ i + (-2) ^ i) / 2 = (4 ^ (k + 1) - 1) / 3 ∧
      ∑ i ∈ range (2 * k + 1), ((2 : ℚ) ^ i - (-2) ^ i) / 2 = 2 * (4 ^ k - 1) / 3 := fun k => by
    rw [← sum_div, ← sum_div, sum_add_distrib, sum_sub_distrib, geom_sum_eq (by norm_num), geom_sum_eq (by norm_num),
      Odd.neg_pow ⟨k, rfl⟩, pow_succ, pow_mul]
    norm_num; constructor <;> ring
  have v : ∀ m : ℕ, (a (2 * m + 2) : ℚ) = (4 ^ (m + 2) - 1) / 3 + 2 ∧ (a (2 * m + 1) : ℚ) = 2 * (4 ^ (m + 1) - 1) / 3 + 1 := fun m => by
    constructor
    · rw [a, rowValue, S, show 2 * (2 * m + 2) + 1 = 2 * (m + 1) + 1 + 2 * (m + 1) by ring, sum_range_add,
        sum_eq_zero (s := range (2 * (m + 1))) (fun i hi => by simp (disch := omega) only [decide_eq_false]; simp), add_zero]
      push_cast
      rw [sum_congr rfl (g := fun i => ((2 : ℚ) ^ i + (-2) ^ i) / 2 + if i = 1 then 2 else 0) fun i hi => ?_, sum_add_distrib,
        (G _).1, sum_ite_eq' _ 1 (fun _ => (2 : ℚ))]
      · simp
      · simp only [mem_range] at hi
        rcases Nat.even_or_odd i with ⟨j, rfl⟩ | ⟨_ | j, rfl⟩ <;> simp (disch := omega) only [decide_eq_true, decide_eq_false]
        · rw [Even.neg_pow ⟨j, rfl⟩, if_neg (by omega)]; simp
        · simp
        · rw [Odd.neg_pow ⟨_, rfl⟩, if_neg (by omega)]; simp
    · rw [a, rowValue, S, show 2 * (2 * m + 1) + 1 = 2 * m + 1 + 1 + (2 * m + 1) by ring, sum_range_add,
        sum_eq_zero (s := range (2 * m + 1)) (fun i hi => by simp (disch := omega) only [decide_eq_false]; simp), add_zero, sum_range_succ]
      push_cast
      rw [sum_congr rfl (g := fun i => ((2 : ℚ) ^ i - (-2) ^ i) / 2 + if i = 0 then 1 else 0) fun i hi => ?_, sum_add_distrib,
        (G _).2, sum_ite_eq' _ 0 (fun _ => (1 : ℚ))]
      · simp (disch := omega) only [decide_eq_true]; simp [pow_succ, pow_mul]; ring
      · simp only [mem_range] at hi
        rcases Nat.even_or_odd i with ⟨_ | j, rfl⟩ | ⟨j, rfl⟩ <;> simp (disch := omega) only [decide_eq_true, decide_eq_false]
        · simp
        · rw [Even.neg_pow ⟨_, rfl⟩, if_neg (by omega)]; simp
        · rw [Odd.neg_pow ⟨j, rfl⟩, if_neg (by omega)]; simp
  have cf : ∀ n, 0 < n → (a n : ℚ) = (3 + 2 * (-1) ^ n + 2 ^ (2 + n)) / 3 := fun n hn => by
    obtain ⟨m, rfl | rfl⟩ : ∃ m, n = 2 * m + 2 ∨ n = 2 * m + 1 := ⟨(n - 1) / 2, by omega⟩
    · simp only [(v m).1, pow_add, pow_mul]; norm_num; ring
    · simp only [(v m).2, pow_add, pow_mul]; norm_num; ring
  have rq : ∀ k, (a (k + 4) : ℚ) = 2 * a (k + 3) + a (k + 2) - 2 * a (k + 1) := fun k => by
    rw [cf _ (by omega), cf _ (by omega), cf _ (by omega), cf _ (by omega)]; ring
  refine ⟨cf, fun n hn => ?_, ?_⟩
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
    exact_mod_cast rq k
  rw [A, PowerSeries.eq_mul_inv_iff_mul_eq (by simp)]
  generalize hg : (fun n => (a n : ℚ)) = g
  have hr : ∀ k, g (k + 4) = 2 * g (k + 3) + g (k + 2) - 2 * g (k + 1) := fun k => by subst hg; exact rq k
  obtain ⟨h0, h1, h2, h3⟩ : g 0 = 1 ∧ g 1 = 3 ∧ g 2 = 7 ∧ g 3 = 11 := by
    subst hg; refine ⟨by decide +kernel, ?_, ?_, ?_⟩ <;> norm_num [cf]
  have e : ∀ (c:ℕ) [c.AtLeastTwo] k (p : ℚ⟦X⟧), coeff k (OfNat.ofNat c * p) = OfNat.ofNat c * coeff k p :=
    fun c _ k p => by rw [← map_ofNat C, coeff_C_mul]
  ext k
  rw [show ∀ g : ℚ⟦X⟧, g * ((1 - X) * (1 + X) * (1 - 2 * X)) = g - 2 * (g * X) - g * X ^ 2 + 2 * (g * X ^ 3) by intro; ring]
  rcases k with _|_|_|_|k <;> simp [e, coeff_mul_X_pow', coeff_X_pow, coeff_X, coeff_zero_mul_X, h0, h1, h2, h3, hr, -coeff_zero_eq_constantCoeff] <;> norm_num
  ring
