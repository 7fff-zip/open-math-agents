import OMAStatements.S_oeis_a089637

open OMA.S_oeis_a089637

theorem OMA.solution : type_of% @OMA.S_oeis_a089637.main := by
  intro h
  apply Set.infinite_iff_exists_gt.mpr
  intro bound
  obtain ⟨p, hp⟩ := h (bound + 1)
  obtain ⟨q, ⟨_, hq, _, _⟩, hcount⟩ := hp.1
  have hle : primeCountBetween p q ≤ q := by
    simpa only [primeCountBetween, Finset.card_range] using
      Finset.card_filter_le (Finset.range q) (fun r => p + 2 < r ∧ r.Prime)
  exact ⟨q, hq, by omega⟩
