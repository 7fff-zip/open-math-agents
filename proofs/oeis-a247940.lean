import OMAStatements.S_oeis_a247940

-- A = 0: v 0 alternates 2, 0, 2, 0, ... (two-step induction), so for n = 6 the sum v 0 m + v 0 6 is 2 or 4,
-- which no m + 6 > 6 divides; hence the set is empty, not infinite.
open OMA.S_oeis_a247940 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a247940.main) := fun h => by
  have key (m) : (v 0 m = 0 ∨ v 0 m = 2) ∧ (v 0 (m+1) = 0 ∨ v 0 (m+1) = 2) := by
    induction m with
    | zero => simp [v]
    | succ m ih => exact ⟨ih.2, by simpa [v] using ih.1⟩
  obtain ⟨m, hm, hd⟩ := (h 0 (by decide) 6 (by norm_num)).nonempty
  rcases (key m).1 with e | e <;> rw [e] at hd <;> have := Int.le_of_dvd (by simp [v]) hd <;> simp [v] at this <;> omega

