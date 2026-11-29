import OMAStatements.S_oeis_a247937

-- A = 0: u 0 alternates 0, 1, 0, 1, ... (two-step induction), so for n = 3 the sum u 0 m + u 0 3 is 1 or 2,
-- which no m + 3 > 3 divides; hence the set is empty, not infinite.
open OMA.S_oeis_a247937 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a247937.main) := fun h => by
  have key (m) : (u 0 m = 0 ∨ u 0 m = 1) ∧ (u 0 (m+1) = 0 ∨ u 0 (m+1) = 1) := by
    induction m with
    | zero => simp [u]
    | succ m ih => exact ⟨ih.2, by simpa [u] using ih.1⟩
  obtain ⟨m, hm, hd⟩ := (h 0 (by decide) 3 (by norm_num)).nonempty
  rcases (key m).1 with e | e <;> rw [e] at hd <;> have := Int.le_of_dvd (by simp [u]) hd <;> simp [u] at this <;> omega

