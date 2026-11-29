import OMAStatements.S_arxiv_2509_24609

theorem OMA.solution : type_of% @OMA.S_arxiv_2509_24609.main := by
  intro n
  obtain ⟨a, b, c, d, h⟩ := Nat.sum_four_squares n
  exact ⟨a, b, c, d, h.symm⟩