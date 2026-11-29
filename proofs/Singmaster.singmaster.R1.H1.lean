import OMAReductions.R_Singmaster_singmaster_R1

-- Step Singmaster.singmaster.R1.H1: hypothesis H1 of reduction Singmaster.singmaster.R1
-- Credit: @<handle>
-- H1 := ∀ t : ℕ, 1 < t → (Singmaster.solutions t).Finite

theorem OMA.solution : OMA.R_Singmaster_singmaster_R1.H1 := by
  -- RESEARCH ATTEMPT (local)
  have bound : ∀ n k : ℕ, 1 ≤ k → k < n → n ≤ Nat.choose n k := by
    intro n
    induction n with
    | zero => intro k hk hkn; omega
    | succ n ih =>
      intro k hk hkn
      by_cases hlt : k < n
      · have hlow := ih k hk hlt
        have hpos := Nat.choose_pos (show k-1 ≤ n by omega)
        rw [Nat.choose_succ_left n k (by omega)]
        omega
      · have he : k = n := by omega
        subst k
        rw [← Nat.choose_symm (Nat.le_succ n)]
        simp
  intro t ht
  apply (Set.finite_Iic (t, t)).subset
  rintro ⟨n, k⟩ h
  rcases h with ⟨hk, hkn, heq⟩
  have hn : n ≤ t := by simpa [heq] using bound n k hk hkn
  exact ⟨hn, by omega⟩

