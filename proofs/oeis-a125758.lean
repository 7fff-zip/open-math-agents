import OMAStatements.S_oeis_a125758

lemma OMA.a125758_word_four :
    OMA.S_oeis_a125758.applyWord (Nat.digits 2 4).reverse ((1 : ℕ) : ℝ) = ((1 : ℕ) : ℝ) := by
  have h : Nat.digits 2 4 = [0, 0, 1] := by norm_num
  rw [h]
  simp [OMA.S_oeis_a125758.applyWord, OMA.S_oeis_a125758.applyBit]
  norm_num

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a125758.main) := by
  intro h
  have := (h 1 one_pos).mp ⟨4, by norm_num, ⟨1, one_pos, OMA.a125758_word_four⟩, OMA.a125758_word_four⟩
  omega
