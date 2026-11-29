import OMAStatements.S_arxiv_2306_15300

-- Problem: Bertrand's postulate (arXiv:2306.15300)
-- Credit: @SulkBash

/-- Bertrand's postulate is `Nat.exists_prime_lt_and_le_two_mul` in Mathlib. -/
theorem OMA.solution : type_of% @OMA.S_arxiv_2306_15300.main := by
  intro n hn
  obtain ⟨p, hp, h1, h2⟩ := Nat.exists_prime_lt_and_le_two_mul n (Nat.pos_iff_ne_zero.mp hn)
  exact ⟨p, hp, h1, h2⟩
