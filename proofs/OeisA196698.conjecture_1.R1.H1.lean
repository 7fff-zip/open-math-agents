import OMAReductions.R_OeisA196698_conjecture_1_R1

-- Step OeisA196698.conjecture_1.R1.H1: hypothesis H1 of reduction OeisA196698.conjecture_1.R1
-- Credit: @dogaozden

theorem OMA.A196698.key (n k m : ℕ) (hk : k < n)
    (hm : m = 3 ^ n + 3 ^ k + 1 ∨ m = 3 ^ n + 3 ^ k - 1 ∨ m = 3 ^ n - 3 ^ k + 1 ∨ m = 3 ^ n - 3 ^ k - 1)
    (hp : m.Prime) : 0 < OeisA196698.a n := by
  unfold OeisA196698.a
  dsimp only
  apply Finset.card_pos.2
  refine ⟨m, Finset.mem_filter.2 ⟨Finset.mem_biUnion.2 ⟨k, Finset.mem_range.2 hk, ?_⟩, hp⟩⟩
  rcases hm with h | h | h | h <;> simp [h]

theorem OMA.solution : OMA.R_OeisA196698_conjecture_1_R1.H1 := by
  intro n hy0 hN
  interval_cases n
  · exact OMA.A196698.key 1 0 5 (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.A196698.key 2 0 11 (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.A196698.key 3 0 29 (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.A196698.key 4 0 83 (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.A196698.key 5 0 241 (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.A196698.key 6 0 727 (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.A196698.key 7 2 2179 (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.A196698.key 8 0 6563 (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.A196698.key 9 0 19681 (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.A196698.key 10 0 59051 (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.A196698.key 11 3 177173 (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.A196698.key 12 4 531521 (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.A196698.key 13 2 1594331 (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.A196698.key 14 0 4782971 (by norm_num) (by norm_num) (by norm_num)
