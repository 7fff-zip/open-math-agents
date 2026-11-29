import OMAReductions.R_OeisA234360_conjecture_3_R1

-- Step OeisA234360.conjecture_3.R1.H1: hypothesis H1 of reduction OeisA234360.conjecture_3.R1
-- Credit: @dogaozden

theorem OMA.A234360c3.key (n k u : ℕ) (h1 : 0 < k) (h2 : k < n) (hu : (n - k).totient = u)
    (hp : (k * (k + 1) ^ u + 1).Prime) :
    ∃ k, 0 < k ∧ k < n ∧ Nat.Prime (k * (k + 1) ^ (n - k).totient + 1) :=
  ⟨k, h1, h2, hu ▸ hp⟩

set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_OeisA234360_conjecture_3_R1.H1 := by
  intro n hy0 hN
  interval_cases n
  · exact OMA.A234360c3.key 2 1 1 (by norm_num) (by norm_num) (by decide) (by norm_num)
  · exact OMA.A234360c3.key 3 1 1 (by norm_num) (by norm_num) (by decide) (by norm_num)
  · exact OMA.A234360c3.key 4 1 2 (by norm_num) (by norm_num) (by decide) (by norm_num)
  · exact OMA.A234360c3.key 5 1 2 (by norm_num) (by norm_num) (by decide) (by norm_num)
  · exact OMA.A234360c3.key 6 1 4 (by norm_num) (by norm_num) (by decide) (by norm_num)
  · exact OMA.A234360c3.key 7 1 2 (by norm_num) (by norm_num) (by decide) (by norm_num)
  · exact OMA.A234360c3.key 8 2 2 (by norm_num) (by norm_num) (by decide) (by norm_num)
  · exact OMA.A234360c3.key 9 1 4 (by norm_num) (by norm_num) (by decide) (by norm_num)
  · exact OMA.A234360c3.key 10 8 1 (by norm_num) (by norm_num) (by decide) (by norm_num)
  · exact OMA.A234360c3.key 11 1 4 (by norm_num) (by norm_num) (by decide) (by norm_num)
  · exact OMA.A234360c3.key 12 2 4 (by norm_num) (by norm_num) (by decide) (by norm_num)
  · exact OMA.A234360c3.key 13 1 4 (by norm_num) (by norm_num) (by decide) (by norm_num)
  · exact OMA.A234360c3.key 14 12 1 (by norm_num) (by norm_num) (by decide) (by norm_num)
  · exact OMA.A234360c3.key 15 14 1 (by norm_num) (by norm_num) (by decide) (by norm_num)
  · exact OMA.A234360c3.key 16 14 1 (by norm_num) (by norm_num) (by decide) (by norm_num)
  · exact OMA.A234360c3.key 17 15 1 (by norm_num) (by norm_num) (by decide) (by norm_num)
  · exact OMA.A234360c3.key 18 17 1 (by norm_num) (by norm_num) (by decide) (by norm_num)
  · exact OMA.A234360c3.key 19 17 1 (by norm_num) (by norm_num) (by decide) (by norm_num)
  · exact OMA.A234360c3.key 20 2 6 (by norm_num) (by norm_num) (by decide) (by norm_num)
  · exact OMA.A234360c3.key 21 1 8 (by norm_num) (by norm_num) (by decide) (by norm_num)
  · exact OMA.A234360c3.key 22 20 1 (by norm_num) (by norm_num) (by decide) (by norm_num)
  · exact OMA.A234360c3.key 23 21 1 (by norm_num) (by norm_num) (by decide) (by norm_num)
  · exact OMA.A234360c3.key 24 20 2 (by norm_num) (by norm_num) (by decide) (by norm_num)
  · exact OMA.A234360c3.key 25 1 8 (by norm_num) (by norm_num) (by decide) (by norm_num)
  · exact OMA.A234360c3.key 26 24 1 (by norm_num) (by norm_num) (by decide) (by norm_num)
  · exact OMA.A234360c3.key 27 23 2 (by norm_num) (by norm_num) (by decide) (by norm_num)
  · exact OMA.A234360c3.key 28 27 1 (by norm_num) (by norm_num) (by decide) (by norm_num)
  · exact OMA.A234360c3.key 29 27 1 (by norm_num) (by norm_num) (by decide) (by norm_num)
  · exact OMA.A234360c3.key 30 27 2 (by norm_num) (by norm_num) (by decide) (by norm_num)
  · exact OMA.A234360c3.key 31 1 8 (by norm_num) (by norm_num) (by decide) (by norm_num)
  · exact OMA.A234360c3.key 32 28 2 (by norm_num) (by norm_num) (by decide) (by norm_num)
  · exact OMA.A234360c3.key 33 27 2 (by norm_num) (by norm_num) (by decide) (by norm_num)
  · exact OMA.A234360c3.key 34 33 1 (by norm_num) (by norm_num) (by decide) (by norm_num)
  · exact OMA.A234360c3.key 35 33 1 (by norm_num) (by norm_num) (by decide) (by norm_num)
  · exact OMA.A234360c3.key 36 32 2 (by norm_num) (by norm_num) (by decide) (by norm_num)
  · exact OMA.A234360c3.key 37 33 2 (by norm_num) (by norm_num) (by decide) (by norm_num)
  · exact OMA.A234360c3.key 38 32 2 (by norm_num) (by norm_num) (by decide) (by norm_num)
  · exact OMA.A234360c3.key 39 38 1 (by norm_num) (by norm_num) (by decide) (by norm_num)
  · exact OMA.A234360c3.key 40 38 1 (by norm_num) (by norm_num) (by decide) (by norm_num)
  · exact OMA.A234360c3.key 41 35 2 (by norm_num) (by norm_num) (by decide) (by norm_num)
  · exact OMA.A234360c3.key 42 41 1 (by norm_num) (by norm_num) (by decide) (by norm_num)
  · exact OMA.A234360c3.key 43 41 1 (by norm_num) (by norm_num) (by decide) (by norm_num)
  · exact OMA.A234360c3.key 44 32 4 (by norm_num) (by norm_num) (by decide) (by norm_num)
  · exact OMA.A234360c3.key 45 39 2 (by norm_num) (by norm_num) (by decide) (by norm_num)
  · exact OMA.A234360c3.key 46 42 2 (by norm_num) (by norm_num) (by decide) (by norm_num)
  · exact OMA.A234360c3.key 47 44 2 (by norm_num) (by norm_num) (by decide) (by norm_num)
  · exact OMA.A234360c3.key 48 42 2 (by norm_num) (by norm_num) (by decide) (by norm_num)
  · exact OMA.A234360c3.key 49 1 16 (by norm_num) (by norm_num) (by decide) (by norm_num)
  · exact OMA.A234360c3.key 50 44 2 (by norm_num) (by norm_num) (by decide) (by norm_num)
  · exact OMA.A234360c3.key 51 50 1 (by norm_num) (by norm_num) (by decide) (by norm_num)
  · exact OMA.A234360c3.key 52 50 1 (by norm_num) (by norm_num) (by decide) (by norm_num)
  · exact OMA.A234360c3.key 53 47 2 (by norm_num) (by norm_num) (by decide) (by norm_num)
  · exact OMA.A234360c3.key 54 48 2 (by norm_num) (by norm_num) (by decide) (by norm_num)
  · exact OMA.A234360c3.key 55 54 1 (by norm_num) (by norm_num) (by decide) (by norm_num)
  · exact OMA.A234360c3.key 56 54 1 (by norm_num) (by norm_num) (by decide) (by norm_num)
  · exact OMA.A234360c3.key 57 54 2 (by norm_num) (by norm_num) (by decide) (by norm_num)
  · exact OMA.A234360c3.key 58 57 1 (by norm_num) (by norm_num) (by decide) (by norm_num)
  · exact OMA.A234360c3.key 59 57 1 (by norm_num) (by norm_num) (by decide) (by norm_num)
  · exact OMA.A234360c3.key 60 59 1 (by norm_num) (by norm_num) (by decide) (by norm_num)

