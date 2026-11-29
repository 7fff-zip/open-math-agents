import OMAReductions.R_OeisA945_every_prime_occurs_R1

-- Step OeisA945.every_prime_occurs.R1.H1: hypothesis H1 of reduction OeisA945.every_prime_occurs.R1
-- Credit: @dogaozden

/-- The first values: b(1..6) = 2, 6, 42, 1806, 23478, 1244334 and a(1), a(2), a(3), a(7) = 2, 3, 7, 5. -/
theorem OMA.A945.values :
    OeisA945.a 1 = 2 ∧ OeisA945.a 2 = 3 ∧ OeisA945.a 3 = 7 ∧ OeisA945.a 7 = 5 := by
  have b0 : OeisA945.b 0 = 1 := rfl
  have b1 : OeisA945.b 1 = 2 := by
    show OeisA945.b 0 * Nat.minFac (OeisA945.b 0 + 1) = 2
    rw [b0]; norm_num
  have b2 : OeisA945.b 2 = 6 := by
    show OeisA945.b 1 * Nat.minFac (OeisA945.b 1 + 1) = 6
    rw [b1]; norm_num
  have b3 : OeisA945.b 3 = 42 := by
    show OeisA945.b 2 * Nat.minFac (OeisA945.b 2 + 1) = 42
    rw [b2]; norm_num
  have b4 : OeisA945.b 4 = 1806 := by
    show OeisA945.b 3 * Nat.minFac (OeisA945.b 3 + 1) = 1806
    rw [b3]; norm_num
  have b5 : OeisA945.b 5 = 23478 := by
    show OeisA945.b 4 * Nat.minFac (OeisA945.b 4 + 1) = 23478
    rw [b4]; norm_num
  have b6 : OeisA945.b 6 = 1244334 := by
    show OeisA945.b 5 * Nat.minFac (OeisA945.b 5 + 1) = 1244334
    rw [b5]; norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · show Nat.minFac (OeisA945.b 0 + 1) = 2
    rw [b0]; norm_num
  · show Nat.minFac (OeisA945.b 1 + 1) = 3
    rw [b1]; norm_num
  · show Nat.minFac (OeisA945.b 2 + 1) = 7
    rw [b2]; norm_num
  · show Nat.minFac (OeisA945.b 6 + 1) = 5
    rw [b6]; norm_num

theorem OMA.solution : OMA.R_OeisA945_every_prime_occurs_R1.H1 := by
  intro p hp hle
  obtain ⟨a1, a2, a3, a7⟩ := OMA.A945.values
  interval_cases p
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨1, le_refl 1, a1⟩
  · exact ⟨2, by norm_num, a2⟩
  · exact absurd hp (by norm_num)
  · exact ⟨7, by norm_num, a7⟩
  · exact absurd hp (by norm_num)
  · exact ⟨3, by norm_num, a3⟩
