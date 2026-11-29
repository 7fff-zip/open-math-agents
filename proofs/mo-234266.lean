import OMAStatements.S_mo_234266

namespace OMA.P_mo_234266

open OMA.S_mo_234266

theorem rep_length (w : List ℕ) (r : ℕ) : (rep w r).length = r * w.length := by
  simp [rep, List.length_flatten, List.map_replicate, List.sum_replicate]

theorem rep_succ (w : List ℕ) (r : ℕ) : rep w (r + 1) = w ++ rep w r := by
  simp [rep, List.replicate_succ, List.flatten_cons]

theorem minimal :
    ∀ (w : List ℕ) (r : ℕ), rep w r = rep [0, 1, 0, 1, 0] 2 → [0, 1, 0, 1, 0].length ≤ w.length := by
  intro w r h
  have hl := congrArg List.length h
  rw [rep_length, rep_length] at hl
  simp only [List.length_cons, List.length_nil] at hl
  by_contra hlt
  simp only [List.length_cons, List.length_nil, not_le] at hlt
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by cases r <;> simp_all⟩
  have hw : w = (rep [0, 1, 0, 1, 0] 2).take w.length := by
    rw [← h, rep_succ]; simp
  have hcases : w.length = 0 ∨ w.length = 1 ∨ w.length = 2 ∨ w.length = 3 ∨ w.length = 4 := by
    omega
  rcases hcases with hk | hk | hk | hk | hk <;> rw [hk] at hw hl
  · omega
  · obtain rfl : r' = 9 := by omega
    rw [hw] at h
    exact absurd h (by decide)
  · obtain rfl : r' = 4 := by omega
    rw [hw] at h
    exact absurd h (by decide)
  · omega
  · omega

theorem not_power : ∀ v : ℕ, [1, 0, 0, 1] ≠ rep [0, 1, 0, 1, 0] v := by
  intro v h
  have hl := congrArg List.length h
  rw [rep_length] at hl
  simp only [List.length_cons, List.length_nil] at hl
  omega

end OMA.P_mo_234266

open OMA.P_mo_234266 in
theorem OMA.solution : type_of% @OMA.S_mo_234266.main := by
  refine ⟨[0, 1, 0, 1, 0], [1, 0, 0, 1], [0, 1, 0, 1, 0, 0, 1], 2, 2, by decide, by decide,
    minimal, by decide, by decide, not_power, by decide, by decide, by decide, by decide⟩
