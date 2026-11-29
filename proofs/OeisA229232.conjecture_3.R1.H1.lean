import OMAReductions.R_OeisA229232_conjecture_3_R1

-- Step OeisA229232.conjecture_3.R1.H1: hypothesis H1 of reduction OeisA229232.conjecture_3.R1
-- Credit: @dogaozden

theorem OMA.A229232.pack3 (n : ℕ) (hn : 0 < n) (f : Fin n → Fin n) (hf : Function.Bijective f)
    (h : ∀ i : Fin n, (2 * ((f i).val + 1) * ((f ⟨(i.val + 1) % n, Nat.mod_lt _ hn⟩).val + 1) + 1).Prime) :
    ∃ π : Equiv.Perm (Fin n), ∀ i : Fin n,
      (2 * ((π i).val + 1) * ((π ⟨(i.val + 1) % n, Nat.mod_lt _ hn⟩).val + 1) + 1).Prime :=
  ⟨Equiv.ofBijective f hf, h⟩

set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_OeisA229232_conjecture_3_R1.H1 := by
  intro n hn hne hN
  interval_cases n
  · exact OMA.A229232.pack3 1 (by norm_num) (![0] : Fin 1 → Fin 1) (by decide) (by decide)
  · exact OMA.A229232.pack3 2 (by norm_num) (![0, 1] : Fin 2 → Fin 2) (by decide) (by decide)
  · exact OMA.A229232.pack3 3 (by norm_num) (![0, 1, 2] : Fin 3 → Fin 3) (by decide) (by decide)
  · exact absurd rfl hne
  · exact OMA.A229232.pack3 5 (by norm_num) (![0, 1, 3, 4, 2] : Fin 5 → Fin 5) (by decide) (by decide)
  · exact OMA.A229232.pack3 6 (by norm_num) (![0, 1, 3, 4, 5, 2] : Fin 6 → Fin 6) (by decide) (by decide)
  · exact OMA.A229232.pack3 7 (by norm_num) (![0, 5, 2, 6, 1, 3, 4] : Fin 7 → Fin 7) (by decide) (by decide)
  · exact OMA.A229232.pack3 8 (by norm_num) (![0, 7, 5, 2, 6, 1, 3, 4] : Fin 8 → Fin 8) (by decide) (by decide)
  · exact OMA.A229232.pack3 9 (by norm_num) (![0, 7, 5, 2, 1, 3, 4, 6, 8] : Fin 9 → Fin 9) (by decide) (by decide)
  · exact OMA.A229232.pack3 10 (by norm_num) (![0, 7, 5, 2, 9, 1, 3, 4, 6, 8] : Fin 10 → Fin 10) (by decide) (by decide)
  · exact OMA.A229232.pack3 11 (by norm_num) (![0, 7, 5, 4, 3, 10, 2, 9, 1, 6, 8] : Fin 11 → Fin 11) (by decide) (by decide)
  · exact OMA.A229232.pack3 12 (by norm_num) (![0, 7, 11, 3, 10, 8, 5, 4, 6, 1, 9, 2] : Fin 12 → Fin 12) (by decide) (by decide)
  · exact OMA.A229232.pack3 13 (by norm_num) (![0, 7, 6, 1, 3, 10, 8, 9, 11, 12, 5, 4, 2] : Fin 13 → Fin 13) (by decide) (by decide)
  · exact OMA.A229232.pack3 14 (by norm_num) (![0, 7, 5, 12, 11, 13, 3, 10, 8, 6, 1, 9, 4, 2] : Fin 14 → Fin 14) (by decide) (by decide)
  · exact OMA.A229232.pack3 15 (by norm_num) (![0, 7, 11, 12, 5, 4, 3, 10, 8, 9, 13, 6, 2, 1, 14] : Fin 15 → Fin 15) (by decide) (by decide)
  · exact OMA.A229232.pack3 16 (by norm_num) (![0, 7, 15, 10, 3, 11, 12, 1, 9, 13, 6, 4, 14, 8, 5, 2] : Fin 16 → Fin 16) (by decide) (by decide)
