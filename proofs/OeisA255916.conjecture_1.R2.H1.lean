import OMAReductions.R_OeisA255916_conjecture_1_R2

-- Step OeisA255916.conjecture_1.R2.H1: hypothesis H1 of reduction OeisA255916.conjecture_1.R2
-- Credit: @dogaozden

theorem OMA.A255916.key (n i x y : ℕ) (hi : i < 2 * n + 3) (hx : x < n + 1) (hy : y < n + 1)
    (h : Nat.generalizedPolygonalNumber 7 ((i : ℤ) - (n + 1 : ℤ)) + Nat.polygonalNumber 8 x +
      Nat.polygonalNumber 9 y = n) : 0 < OeisA255916.a n := by
  unfold OeisA255916.a
  dsimp only
  apply Finset.sum_pos' (fun _ _ => Nat.zero_le _)
  refine ⟨i, Finset.mem_range.2 hi, ?_⟩
  apply Finset.sum_pos' (fun _ _ => Nat.zero_le _)
  refine ⟨x, Finset.mem_range.2 hx, ?_⟩
  apply Finset.sum_pos' (fun _ _ => Nat.zero_le _)
  refine ⟨y, Finset.mem_range.2 hy, ?_⟩
  rw [if_pos h]; exact Nat.one_pos

theorem OMA.solution : OMA.R_OeisA255916_conjecture_1_R2.H1 := by
  intro n  hN
  interval_cases n
  · exact OMA.A255916.key 0 1 0 0 (by norm_num) (by norm_num) (by norm_num) (by decide)
  · exact OMA.A255916.key 1 2 0 1 (by norm_num) (by norm_num) (by norm_num) (by decide)
  · exact OMA.A255916.key 2 3 1 1 (by norm_num) (by norm_num) (by norm_num) (by decide)
  · exact OMA.A255916.key 3 5 1 1 (by norm_num) (by norm_num) (by norm_num) (by decide)
  · exact OMA.A255916.key 4 4 0 0 (by norm_num) (by norm_num) (by norm_num) (by decide)
  · exact OMA.A255916.key 5 5 0 1 (by norm_num) (by norm_num) (by norm_num) (by decide)
  · exact OMA.A255916.key 6 6 1 1 (by norm_num) (by norm_num) (by norm_num) (by decide)
  · exact OMA.A255916.key 7 10 0 0 (by norm_num) (by norm_num) (by norm_num) (by decide)
  · exact OMA.A255916.key 8 9 2 0 (by norm_num) (by norm_num) (by norm_num) (by decide)
  · exact OMA.A255916.key 9 10 0 2 (by norm_num) (by norm_num) (by norm_num) (by decide)
  · exact OMA.A255916.key 10 11 1 2 (by norm_num) (by norm_num) (by norm_num) (by decide)
  · exact OMA.A255916.key 11 13 1 2 (by norm_num) (by norm_num) (by norm_num) (by decide)
  · exact OMA.A255916.key 12 12 2 0 (by norm_num) (by norm_num) (by norm_num) (by decide)
  · exact OMA.A255916.key 13 12 0 0 (by norm_num) (by norm_num) (by norm_num) (by decide)
  · exact OMA.A255916.key 14 13 0 1 (by norm_num) (by norm_num) (by norm_num) (by decide)
  · exact OMA.A255916.key 15 14 1 1 (by norm_num) (by norm_num) (by norm_num) (by decide)
  · exact OMA.A255916.key 16 19 0 2 (by norm_num) (by norm_num) (by norm_num) (by decide)
  · exact OMA.A255916.key 17 18 2 2 (by norm_num) (by norm_num) (by norm_num) (by decide)
  · exact OMA.A255916.key 18 20 2 2 (by norm_num) (by norm_num) (by norm_num) (by decide)
  · exact OMA.A255916.key 19 23 0 1 (by norm_num) (by norm_num) (by norm_num) (by decide)
  · exact OMA.A255916.key 20 24 1 1 (by norm_num) (by norm_num) (by norm_num) (by decide)
  · exact OMA.A255916.key 21 20 2 0 (by norm_num) (by norm_num) (by norm_num) (by decide)
  · exact OMA.A255916.key 22 21 0 2 (by norm_num) (by norm_num) (by norm_num) (by decide)
  · exact OMA.A255916.key 23 22 1 2 (by norm_num) (by norm_num) (by norm_num) (by decide)
  · exact OMA.A255916.key 24 25 0 3 (by norm_num) (by norm_num) (by norm_num) (by decide)
  · exact OMA.A255916.key 25 25 3 0 (by norm_num) (by norm_num) (by norm_num) (by decide)
  · exact OMA.A255916.key 26 26 3 1 (by norm_num) (by norm_num) (by norm_num) (by decide)
  · exact OMA.A255916.key 27 25 0 0 (by norm_num) (by norm_num) (by norm_num) (by decide)
  · exact OMA.A255916.key 28 26 0 1 (by norm_num) (by norm_num) (by norm_num) (by decide)
  · exact OMA.A255916.key 29 27 1 1 (by norm_num) (by norm_num) (by norm_num) (by decide)
  · exact OMA.A255916.key 30 29 2 2 (by norm_num) (by norm_num) (by norm_num) (by decide)
  · exact OMA.A255916.key 31 33 3 2 (by norm_num) (by norm_num) (by norm_num) (by decide)
  · exact OMA.A255916.key 32 33 2 3 (by norm_num) (by norm_num) (by norm_num) (by decide)
  · exact OMA.A255916.key 33 35 2 3 (by norm_num) (by norm_num) (by norm_num) (by decide)
  · exact OMA.A255916.key 34 33 3 0 (by norm_num) (by norm_num) (by norm_num) (by decide)
  · exact OMA.A255916.key 35 33 2 0 (by norm_num) (by norm_num) (by norm_num) (by decide)
  · exact OMA.A255916.key 36 34 0 2 (by norm_num) (by norm_num) (by norm_num) (by decide)
  · exact OMA.A255916.key 37 35 1 2 (by norm_num) (by norm_num) (by norm_num) (by decide)
  · exact OMA.A255916.key 38 37 1 3 (by norm_num) (by norm_num) (by norm_num) (by decide)
  · exact OMA.A255916.key 39 42 2 3 (by norm_num) (by norm_num) (by norm_num) (by decide)
  · exact OMA.A255916.key 40 41 4 0 (by norm_num) (by norm_num) (by norm_num) (by decide)

