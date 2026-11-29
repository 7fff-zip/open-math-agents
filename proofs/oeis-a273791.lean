import OMAStatements.S_oeis_a273791

set_option maxHeartbeats 0 in
open OMA.S_oeis_a273791 Finset PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a273791.main := by
  have U : ∀ r t f, stateOf r t = f → stateOf r (t + 1) = fun p => ruleOf r (f p) ((nbrs p).countP f) := fun r t f h => by subst h; rfl
  have sp : ∀ x : ℤ, x < -2 ∨ x = -2 ∨ x = -1 ∨ x = 0 ∨ x = 1 ∨ x = 2 ∨ 2 < x := by omega
  obtain ⟨a1, a2, d1, d2, b1, b2, b3⟩ :
      (fun p => ruleOf 931 (decide (p = (0, 0))) ((nbrs p).countP fun q => decide (q = (0, 0)))) =
        (fun p : ℤ × ℤ => decide ¬(p.1 = 0 ∧ (p.2 = 1 ∨ p.2 = -1) ∨ p.2 = 0 ∧ (p.1 = 1 ∨ p.1 = -1))) ∧
      (fun p => ruleOf 931 (decide ¬(p.1 = 0 ∧ (p.2 = 1 ∨ p.2 = -1) ∨ p.2 = 0 ∧ (p.1 = 1 ∨ p.1 = -1))) ((nbrs p).countP fun p => decide ¬(p.1 = 0 ∧ (p.2 = 1 ∨ p.2 = -1) ∨ p.2 = 0 ∧ (p.1 = 1 ∨ p.1 = -1)))) = (fun _ => true) ∧
      (fun p => ruleOf 901 (decide (p = (0, 0))) ((nbrs p).countP fun q => decide (q = (0, 0)))) =
        (fun p : ℤ × ℤ => decide ¬(p.1 = 0 ∧ p.2 = 0)) ∧
      (fun p => ruleOf 901 (decide ¬(p.1 = 0 ∧ p.2 = 0)) ((nbrs p).countP fun p => decide ¬(p.1 = 0 ∧ p.2 = 0))) = (fun _ => true) ∧
      (fun p => ruleOf 643 (decide (p = (0, 0))) ((nbrs p).countP fun q => decide (q = (0, 0)))) =
        (fun p : ℤ × ℤ => decide ¬(p.1 = 0 ∧ (p.2 = 1 ∨ p.2 = -1) ∨ p.2 = 0 ∧ (p.1 = 1 ∨ p.1 = -1))) ∧
      (fun p => ruleOf 643 (decide ¬(p.1 = 0 ∧ (p.2 = 1 ∨ p.2 = -1) ∨ p.2 = 0 ∧ (p.1 = 1 ∨ p.1 = -1)))
        ((nbrs p).countP fun p => decide ¬(p.1 = 0 ∧ (p.2 = 1 ∨ p.2 = -1) ∨ p.2 = 0 ∧ (p.1 = 1 ∨ p.1 = -1)))) =
        (fun p : ℤ × ℤ => decide ¬(-1 ≤ p.1 ∧ p.1 ≤ 1 ∧ -1 ≤ p.2 ∧ p.2 ≤ 1 ∧ ¬(p.1 = 0 ∧ p.2 = 0))) ∧
      (fun p => ruleOf 643 (decide ¬(-1 ≤ p.1 ∧ p.1 ≤ 1 ∧ -1 ≤ p.2 ∧ p.2 ≤ 1 ∧ ¬(p.1 = 0 ∧ p.2 = 0)))
        ((nbrs p).countP fun p => decide ¬(-1 ≤ p.1 ∧ p.1 ≤ 1 ∧ -1 ≤ p.2 ∧ p.2 ≤ 1 ∧ ¬(p.1 = 0 ∧ p.2 = 0)))) =
        (fun p : ℤ × ℤ => decide ¬(-1 ≤ p.1 ∧ p.1 ≤ 1 ∧ -1 ≤ p.2 ∧ p.2 ≤ 1 ∧ ¬(p.1 = 0 ∧ p.2 = 0))) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> funext ⟨x, y⟩ <;> rcases sp x with h|h|h|h|h|h|h <;> rcases sp y with g|g|g|g|g|g|g <;>
      simp (disch := omega) only [nbrs, List.countP_cons, List.countP_nil, Prod.mk.injEq, decide_eq_true, decide_eq_false] <;> decide
  have T : ∀ t, stateOf 931 (t + 2) = (fun _ => true) ∧ stateOf 901 (t + 2) = (fun _ => true) ∧ stateOf 643 (t + 2) = fun p => decide ¬(-1 ≤ p.1 ∧ p.1 ≤ 1 ∧ -1 ≤ p.2 ∧ p.2 ≤ 1 ∧ ¬(p.1 = 0 ∧ p.2 = 0)) := by
    intro t; induction t with
    | zero => exact ⟨(U _ _ _ ((U _ _ _ rfl).trans a1)).trans a2, (U _ _ _ ((U _ _ _ rfl).trans d1)).trans d2, (U _ _ _ ((U _ _ _ rfl).trans b1)).trans b2⟩
    | succ t ih => exact ⟨(U _ _ _ ih.1).trans (funext fun _ => by simp [ruleOf, nbrs]; decide),
        (U _ _ _ ih.2.1).trans (funext fun _ => by simp [ruleOf, nbrs]; decide), (U _ _ _ ih.2.2).trans b3⟩
  have E : ∀ t, state t = stateOf 931 t := fun t => by
    induction t with
    | zero => rfl
    | succ t ih => funext p; simp only [state, stateOf, ih]; rfl
  have cz : ∀ k, a (k + 2) = 8 * (3 + k) := fun k => by
    simp only [a, E, show k + 2 + 1 = k + 1 + 2 by ring, (T _).1]; simp; ring
  have K : ∀ t, 2 ≤ t → ((∑ x ∈ range (2 * t + 1), ∑ y ∈ range (2 * t + 1),
      if stateOf 643 t ((x : ℤ) - t, (y : ℤ) - t) then 1 else 0 : ℕ) : ℤ) = (2 * t + 1) ^ 2 - 8 := fun t ht => by
    obtain ⟨s, rfl⟩ : ∃ s, t = s + 2 := ⟨t - 2, by omega⟩
    rw [(T s).2.2]; push_cast
    calc _ = ∑ x ∈ range (2 * (s + 2) + 1), ∑ y ∈ range (2 * (s + 2) + 1), (1 - ((if x = s + 1 then 1 else 0) + (if x = s + 2 then 1 else 0) +
          (if x = s + 3 then 1 else 0)) * ((if y = s + 1 then 1 else 0) + (if y = s + 2 then 1 else 0) + (if y = s + 3 then 1 else 0)) +
          (if x = s + 2 then 1 else 0) * (if y = s + 2 then 1 else 0) : ℤ) :=
        sum_congr rfl fun x _ => sum_congr rfl fun y _ => by simp only [decide_eq_true_eq]; split_ifs <;> omega
      _ = _ := by
        simp [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul, sum_ite_eq', show s + 1 < 2 * (s + 2) + 1 by omega,
          show s + 2 < 2 * (s + 2) + 1 by omega, show s + 3 < 2 * (s + 2) + 1 by omega]
        ring
  have c0 : a 0 = 4 := by decide
  have c1 : a 1 = 20 := by decide
  obtain ⟨v2, v3⟩ : a 2 = 24 ∧ a 3 = 32 := ⟨cz 0, cz 1⟩
  refine ⟨fun n h => ?_, fun n h => ?_, fun n h => ?_, fun n h => ?_, ?_⟩
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    rw [cz]; push_cast; ring
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    rw [cz]; simp only [aOf, show k + 2 + 1 = k + 1 + 2 by ring, (T _).2.1]; simp; ring
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    rw [cz, aOf, K _ (by omega), K _ (by omega)]; push_cast; ring
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
    rw [show k + 4 - 1 = k + 1 + 2 by omega, show k + 4 - 2 = k + 2 by omega, show k + 4 = k + 2 + 2 by omega, cz, cz, cz]; push_cast; ring
  rw [A, PowerSeries.eq_mul_inv_iff_mul_eq (by simp)]
  have e : ∀ (c:ℕ) [c.AtLeastTwo] k (p : ℚ⟦X⟧), coeff k (OfNat.ofNat c * p) = OfNat.ofNat c * coeff k p :=
    fun c _ k p => by rw [← map_ofNat C, coeff_C_mul]
  have f : ∀ k, coeff k (4 : ℚ⟦X⟧) = if k = 0 then 4 else 0 := fun k => by rw [← map_ofNat C, coeff_C]
  ext k
  rw [show ∀ g : ℚ⟦X⟧, g * (1 - X) ^ 2 = g - 2 * (g * X) + g * X ^ 2 by intro; ring,
    show (4 * (1 + 3 * X - 3 * X ^ 2 + X ^ 3) : ℚ⟦X⟧) = 4 + 12 * X - 12 * X ^ 2 + 4 * X ^ 3 by ring]
  rcases k with _|_|_|_|k <;> simp [e, coeff_mul_X_pow', coeff_X_pow, coeff_X, coeff_zero_mul_X, f, c0, c1, v2, v3, -coeff_zero_eq_constantCoeff] <;> norm_num
  rw [show k + 1 + 1 + 1 + 1 = k + 2 + 2 by ring, show k + 3 = k + 1 + 2 by ring, cz, cz, cz]; push_cast; ring
