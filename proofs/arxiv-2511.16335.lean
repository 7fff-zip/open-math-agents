import OMAStatements.S_arxiv_2511_16335

theorem OMA.solution : type_of% @OMA.S_arxiv_2511_16335.main := by
  intro α
  rintro ⟨f, hs⟩
  obtain ⟨x, hx⟩ := hs {x | x ∉ f x}
  have hd : x ∈ f x ↔ x ∉ f x := by
    conv_lhs => rw [hx]
    rfl
  by_cases h : x ∈ f x
  · exact hd.mp h h
  · exact h (hd.mpr h)