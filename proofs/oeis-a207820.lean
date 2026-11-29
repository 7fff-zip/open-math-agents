import OMAStatements.S_oeis_a207820

open OMA.S_oeis_a207820

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a207820.main) := by
  have first : Nat.nth P 0 = 2 := by
    rw [Nat.nth_zero]
    apply IsLeast.csInf_eq
    refine ⟨show P 2 by unfold P; decide, ?_⟩
    intro x hx
    exact (show P x from hx).1.two_le
  have second : Nat.nth P 1 = 3 := by
    rw [Nat.nth_eq_sInf]
    apply IsLeast.csInf_eq
    refine ⟨⟨show P 3 by unfold P; decide, ?_⟩, ?_⟩
    · intro k hk
      have : k = 0 := by omega
      rw [this, first]
      decide
    · intro x hx
      change P x ∧ (∀ k < 1, Nat.nth P k < x) at hx
      have := hx.2 0 (by decide)
      rw [first] at this
      omega
  have bound : a 3 ≤ 2 := by
    unfold a
    apply csInf_le'
    refine ⟨0, first.symm, ?_⟩
    intro q hq hinterval
    rw [show (0 : ℕ) + 1 = 1 by decide, second] at hinterval
    have hq' : q = 7 ∨ q = 8 := by omega
    rcases hq' with rfl | rfl
    · exact (show ¬ P 7 by unfold P; decide) hq
    · exact (show ¬ P 8 by unfold P; decide) hq
  intro h
  obtain ⟨hp, hc⟩ := h 3 (by decide)
  have heq : a 3 = 2 := le_antisymm bound hp.two_le
  rw [heq] at hc
  exact (show ¬ Nat.Prime (2 + 4) by decide) hc
