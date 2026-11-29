import OMAReductions.R_OeisA229232_conjecture_2_R1

-- Step OeisA229232.conjecture_2.R1.H1: hypothesis H1 of reduction OeisA229232.conjecture_2.R1
-- Credit: @dogaozden

theorem OMA.A229232.pack2 (n : ℕ) (hn : 0 < n) (f : Fin n → Fin n) (hf : Function.Bijective f)
    (h : ∀ i : Fin n, (2 * ((f i).val + 1) * ((f ⟨(i.val + 1) % n, Nat.mod_lt _ hn⟩).val + 1) - 1).Prime) :
    ∃ π : Equiv.Perm (Fin n), ∀ i : Fin n,
      (2 * ((π i).val + 1) * ((π ⟨(i.val + 1) % n, Nat.mod_lt _ hn⟩).val + 1) - 1).Prime :=
  ⟨Equiv.ofBijective f hf, h⟩

set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_OeisA229232_conjecture_2_R1.H1 := by
  intro n hn  hN
  interval_cases n
  · exact OMA.A229232.pack2 2 (by norm_num) (![0, 1] : Fin 2 → Fin 2) (by decide) (by decide)
  · exact OMA.A229232.pack2 3 (by norm_num) (![0, 1, 2] : Fin 3 → Fin 3) (by decide) (by decide)
  · exact OMA.A229232.pack2 4 (by norm_num) (![0, 1, 2, 3] : Fin 4 → Fin 4) (by decide) (by decide)
  · exact OMA.A229232.pack2 5 (by norm_num) (![0, 3, 2, 4, 1] : Fin 5 → Fin 5) (by decide) (by decide)
  · exact OMA.A229232.pack2 6 (by norm_num) (![0, 3, 2, 4, 1, 5] : Fin 6 → Fin 6) (by decide) (by decide)
  · exact OMA.A229232.pack2 7 (by norm_num) (![0, 3, 2, 4, 1, 5, 6] : Fin 7 → Fin 7) (by decide) (by decide)
  · exact OMA.A229232.pack2 8 (by norm_num) (![0, 3, 5, 6, 2, 7, 4, 1] : Fin 8 → Fin 8) (by decide) (by decide)
  · exact OMA.A229232.pack2 9 (by norm_num) (![0, 6, 5, 3, 8, 4, 7, 1, 2] : Fin 9 → Fin 9) (by decide) (by decide)
  · exact OMA.A229232.pack2 10 (by norm_num) (![0, 6, 9, 3, 5, 1, 7, 4, 8, 2] : Fin 10 → Fin 10) (by decide) (by decide)
  · exact OMA.A229232.pack2 11 (by norm_num) (![0, 6, 9, 3, 5, 10, 1, 7, 4, 8, 2] : Fin 11 → Fin 11) (by decide) (by decide)
  · exact OMA.A229232.pack2 12 (by norm_num) (![0, 3, 9, 6, 5, 10, 4, 7, 1, 11, 2, 8] : Fin 12 → Fin 12) (by decide) (by decide)
  · exact OMA.A229232.pack2 13 (by norm_num) (![0, 3, 12, 6, 9, 8, 10, 4, 7, 11, 2, 1, 5] : Fin 13 → Fin 13) (by decide) (by decide)
  · exact OMA.A229232.pack2 14 (by norm_num) (![0, 3, 12, 6, 9, 11, 7, 13, 10, 1, 4, 5, 8, 2] : Fin 14 → Fin 14) (by decide) (by decide)
  · exact OMA.A229232.pack2 15 (by norm_num) (![0, 3, 12, 6, 9, 11, 7, 13, 10, 1, 4, 5, 8, 14, 2] : Fin 15 → Fin 15) (by decide) (by decide)
  · exact OMA.A229232.pack2 16 (by norm_num) (![0, 9, 3, 12, 6, 15, 5, 10, 13, 7, 1, 4, 8, 2, 11, 14] : Fin 16 → Fin 16) (by decide) (by decide)
