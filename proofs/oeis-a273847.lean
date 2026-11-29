import OMAStatements.S_oeis_a273847

open OMA.S_oeis_a273847 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a273847.main := by
  obtain ⟨h1, h2, h3, h4, h5⟩ : step 969 (state 969 0) = (fun p => decide (¬(p.1 = 0 ∧ -1 ≤ p.2 ∧ p.2 ≤ 1 ∨ p.2 = 0 ∧ -1 ≤ p.1 ∧ p.1 ≤ 1))) ∧
      step 969 (fun p => decide (¬(p.1 = 0 ∧ -1 ≤ p.2 ∧ p.2 ≤ 1 ∨ p.2 = 0 ∧ -1 ≤ p.1 ∧ p.1 ≤ 1))) = (fun p => decide (¬((p.1 = 1 ∨ p.1 = -1) ∧ (p.2 = 1 ∨ p.2 = -1)))) ∧
      step 969 (fun p => decide (¬((p.1 = 1 ∨ p.1 = -1) ∧ (p.2 = 1 ∨ p.2 = -1)))) = (fun p => decide (¬(p.1 = 0 ∧ (p.2 = 1 ∨ p.2 = -1) ∨ p.2 = 0 ∧ (p.1 = 1 ∨ p.1 = -1)))) ∧
      step 969 (fun p => decide (¬(p.1 = 0 ∧ (p.2 = 1 ∨ p.2 = -1) ∨ p.2 = 0 ∧ (p.1 = 1 ∨ p.1 = -1)))) = (fun p => decide (¬((p.1 = 1 ∨ p.1 = -1) ∧ (p.2 = 1 ∨ p.2 = -1) ∨ p.1 = 0 ∧ p.2 = 0))) ∧
      step 969 (fun p => decide (¬((p.1 = 1 ∨ p.1 = -1) ∧ (p.2 = 1 ∨ p.2 = -1) ∨ p.1 = 0 ∧ p.2 = 0))) = fun _ => true := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> funext ⟨x, y⟩ <;>
      rcases (by omega : x < -2 ∨ x = -2 ∨ x = -1 ∨ x = 0 ∨ x = 1 ∨ x = 2 ∨ 2 < x) with h|h|h|h|h|h|h <;>
      rcases (by omega : y < -2 ∨ y = -2 ∨ y = -1 ∨ y = 0 ∨ y = 1 ∨ y = 2 ∨ 2 < y) with g|g|g|g|g|g|g <;>
      simp (disch := omega) only [step, state, decide_eq_true, decide_eq_false] <;> decide
  have hs : ∀ n, state 969 (n + 5) = fun _ => true := fun n => by
    induction n with
    | zero => exact h5 ▸ h4 ▸ h3 ▸ h2 ▸ h1 ▸ rfl
    | succ n ih => exact (congrArg (step 969) ih).trans (funext fun _ => by simp only [step, Bool.toNat_true]; decide)
  have ha : ∀ n, 4 < n → a n = (1 + 2 * n) ^ 2 := fun n hn => by
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 5 := ⟨n - 5, by omega⟩
    simp [a, count, hs]; rw [show ((k:ℤ) + 5 + 1 - (-5 + -k)).toNat = 1 + 2 * (k + 5) by omega]; ring
  have rq : ∀ k, (a (k + 8) : ℚ) = 3 * a (k + 7) - 3 * a (k + 6) + a (k + 5) := fun k => by
    rw [ha _ (by omega), ha _ (by omega), ha _ (by omega), ha _ (by omega)]; push_cast; ring
  refine ⟨ha, fun n hn => ?_, ?_⟩
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 8 := ⟨n - 8, by omega⟩
    exact_mod_cast rq k
  rw [A, PowerSeries.eq_mul_inv_iff_mul_eq (by simp)]
  generalize hg : (fun n => (a n : ℚ)) = g
  have hr : ∀ k, g (k + 8) = 3 * g (k + 7) - 3 * g (k + 6) + g (k + 5) := fun k => by
    subst hg; exact rq k
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩ : g 0 = 1 ∧ g 1 = 4 ∧ g 2 = 21 ∧ g 3 = 45 ∧ g 4 = 76 ∧ g 5 = 121 ∧ g 6 = 169 ∧ g 7 = 225 := by
    have t2 : state 969 2 = _ := (congrArg (step 969) h1).trans h2
    have t3 : state 969 3 = _ := (congrArg (step 969) t2).trans h3
    have : a 0 = 1 ∧ a 1 = 4 ∧ a 2 = 21 ∧ a 3 = 45 ∧ a 4 = 76 := by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rw [a, count]
      · decide +kernel
      · rw [show state 969 1 = _ from h1]; decide +kernel
      · rw [t2]; decide +kernel
      · rw [t3]; decide +kernel
      · rw [show state 969 4 = _ from (congrArg (step 969) t3).trans h4]; decide +kernel
    subst hg; norm_num [this, ha 5, ha 6, ha 7]
  have e : ∀ (c:ℕ) [c.AtLeastTwo] k (p : ℚ⟦X⟧), coeff k (OfNat.ofNat c * p) = OfNat.ofNat c * coeff k p :=
    fun c _ k p => by rw [← map_ofNat C, coeff_C_mul]
  ext k
  rw [show ∀ g : ℚ⟦X⟧, g * (1 - X) ^ 3 = g - 3 * (g * X) + 3 * (g * X ^ 2) - g * X ^ 3 by intro; ring]
  rcases k with _|_|_|_|_|_|_|_|k <;> simp [e, coeff_mul_X_pow', coeff_X_pow, coeff_X, coeff_zero_mul_X, e0, e1, e2, e3, e4, e5, e6, e7, hr, -coeff_zero_eq_constantCoeff] <;> norm_num
  ring
