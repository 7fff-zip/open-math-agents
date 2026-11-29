import OMAStatements.S_oeis_a101229

open OMA.S_oeis_a101229

theorem OMA.A101229.ten : step^[10] start = (3, false, {4, 16, 10}) := by
  decide

theorem OMA.A101229.tail (k : ℕ) :
    (step^[10 + k] start).1 = 3 * 2 ^ k ∧ (step^[10 + k] start).2.2 = {4, 16, 10} := by
  induction k with
  | zero => simp [OMA.A101229.ten]
  | succ k ih =>
    rw [← Nat.add_assoc, Function.iterate_succ_apply']
    generalize step^[10 + k] start = s at ih ⊢
    obtain ⟨h1, h2⟩ := ih
    have hmod : ¬ s.1 % 3 = 1 := by
      rw [h1, Nat.mul_mod_right]; decide
    unfold step
    rw [if_neg (fun h => hmod h.2.1)]
    exact ⟨by rw [h1, pow_succ]; ring, h2⟩

theorem OMA.solution : type_of% @OMA.S_oeis_a101229.main := by
  refine ⟨11, fun k => ?_, fun k x h => ?_⟩
  · unfold a
    rw [show 11 + k - 1 = 10 + k by omega]
    exact (OMA.A101229.tail k).1
  · have := congrArg (· % 3) h
    simp [Nat.mul_mod_right, Nat.add_mod] at this
