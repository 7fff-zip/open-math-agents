import OMAStatements.S_oeis_a073046

open OMA.S_oeis_a073046

theorem OMA.solution : type_of% @OMA.S_oeis_a073046.main := by
  classical
  intro goldbach n hn
  obtain ⟨p, q, hp, hq, hsum⟩ := goldbach (2 * n) (by omega) ⟨n, by omega⟩
  have existsProduct : ∃ m : ℕ, m ∈ candidateProducts n :=
    ⟨p * q, p, q, hp, hq, hsum.symm, rfl⟩
  refine ⟨Nat.find existsProduct, Nat.find_spec existsProduct, ?_⟩
  intro m hm
  exact Nat.find_min' existsProduct hm
