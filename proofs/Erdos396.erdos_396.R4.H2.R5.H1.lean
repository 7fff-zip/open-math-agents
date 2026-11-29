import OMAReductions.R_Erdos396_erdos_396_R4_H2_R5

-- Credit: @Oceanswave
/-! Exact Kummer base-`p` carry-count formula (`Erdos396.erdos_396.R4.H2.R5.H1`). -/

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R4_H2_R5.H1 := by
  intro p n hp _
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul,
    Nat.factorization_choose' hp (show Nat.log p (n + n) < Nat.log p (2 * n) + 1 by
      rw [← two_mul]; omega), ← two_mul]
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_Icc]
  constructor <;> rintro ⟨⟨h1, h2⟩, h3⟩ <;> exact ⟨⟨h1, by omega⟩, by omega⟩
