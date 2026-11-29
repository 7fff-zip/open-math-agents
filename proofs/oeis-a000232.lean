import OMAStatements.S_oeis_a000232

-- First proof: @SSmurf (#41926). Lean statement: @luciusacarr (#36126).
open OMA.S_oeis_a000232 in
theorem OMA.solution : type_of% @OMA.S_oeis_a000232.main := by
  intro h n hn
  -- Taking differences switches the parity of the whole tail just once.
  have par (m k : ℕ) (hk : 1 ≤ k) : Odd (T m k) ↔ (k = 1 ↔ m ≠ 0) := by
    induction m generalizing k with
    | zero =>
      by_cases h1 : k = 1
      · subst k
        norm_num [T, Nat.nth_prime_zero_eq_two]
      · have hlt := Nat.nth_strictMono Nat.infinite_setOfPred_prime (show 0 < k - 1 by omega)
        rw [Nat.nth_prime_zero_eq_two] at hlt
        have ho := (Nat.prime_nth_prime (k - 1)).odd_of_ne_two (ne_of_gt hlt)
        simpa [h1, T] using ho
    | succ m ih =>
      rw [T, odd_abs, Int.odd_sub, ← Int.not_odd_iff_even, ih (k+1) (by omega), ih k hk]
      simp only [show k + 1 ≠ 1 by omega, false_iff]
      tauto
  have hodd := (par n 1 le_rfl).2 (by simp [show n ≠ 0 by omega])
  have hle : T n 1 ≤ 2 := by
    by_contra! hl
    have hmem : 1 ∈ {k : ℕ | 1 ≤ k ∧ 2 < T n k} := ⟨le_rfl, hl⟩
    have hfirst := Nat.sInf_le hmem
    have hrow := h n hn
    unfold a at hrow
    omega
  have hnonneg : 0 ≤ T n 1 := by
    cases n with
    | zero => omega
    | succ n => exact abs_nonneg _
  obtain ⟨c, hc⟩ := hodd
  omega
