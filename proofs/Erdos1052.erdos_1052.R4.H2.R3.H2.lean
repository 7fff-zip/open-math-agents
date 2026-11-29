import OMAReductions.R_Erdos1052_erdos_1052_R4_H2_R3

-- Credit: @Oceanswave
/-! Lower-bound and parity-size dichotomy for repeated odd prime powers (`Erdos1052.erdos_1052.R4.H2.R3.H2`). -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H2_R3.H2 := by
  intro n _ p hp
  obtain ⟨hpM, hp2, hge2⟩ := Finset.mem_filter.mp hp
  have hpP : p.Prime := Nat.prime_of_mem_primeFactors hpM
  have hpOdd : Odd p := hpP.odd_of_ne_two hp2
  have hp3 : 3 ≤ p := by have := hpP.two_le; omega
  have hge9 : 9 ≤ p ^ n.factorization p := by
    calc 9 = 3 ^ 2 := by norm_num
      _ ≤ p ^ 2 := Nat.pow_le_pow_left hp3 2
      _ ≤ p ^ n.factorization p := Nat.pow_le_pow_right hpP.pos hge2
  refine ⟨hge9, ?_⟩
  rcases Nat.even_or_odd (n.factorization p) with he | ho
  · left
    obtain ⟨m, hm⟩ := he
    have hp4 : p % 4 = 1 ∨ p % 4 = 3 := by have := Nat.odd_iff.mp hpOdd; omega
    have hsq4 : (p * p) % 4 = 1 := by
      rw [Nat.mul_mod]; rcases hp4 with h | h <;> rw [h]
    have hpow4 : ∀ j : ℕ, p ^ (j + j) % 4 = 1 := by
      intro j
      induction j with
      | zero => norm_num
      | succ j ih =>
        have hstep : p ^ (j + 1 + (j + 1)) = p ^ (j + j) * (p * p) := by ring
        rw [hstep, Nat.mul_mod, ih, hsq4]
    have hm4 : p ^ (m + m) % 4 = 1 := hpow4 m
    refine ⟨⟨m, hm⟩, ?_, ?_⟩
    · rw [hm]
      have hne : 1 + p ^ (m + m) ≠ 0 := by positivity
      have h2d : 2 ^ 1 ∣ 1 + p ^ (m + m) := by omega
      have h4nd : ¬ 2 ^ 2 ∣ 1 + p ^ (m + m) := by omega
      have h1 := (Nat.prime_two.pow_dvd_iff_le_factorization hne).mp h2d
      have h2 : ¬ 2 ≤ (1 + p ^ (m + m)).factorization 2 :=
        fun h => h4nd ((Nat.prime_two.pow_dvd_iff_le_factorization hne).mpr h)
      omega
    · rw [hm, pow_add]
      have hr : p ^ m % 3 = 0 ∨ p ^ m % 3 = 1 ∨ p ^ m % 3 = 2 := by omega
      have hmul : (p ^ m * p ^ m) % 3 = (p ^ m % 3 * (p ^ m % 3)) % 3 := Nat.mul_mod _ _ 3
      intro h3
      have h0 : (1 + p ^ m * p ^ m) % 3 = 0 := Nat.mod_eq_zero_of_dvd h3
      rcases hr with h | h | h <;> rw [h] at hmul <;> omega
  · right
    have hge3 : 3 ≤ n.factorization p := by obtain ⟨k, hk⟩ := ho; omega
    have hge27 : 27 ≤ p ^ n.factorization p := by
      calc 27 = 3 ^ 3 := by norm_num
        _ ≤ p ^ 3 := Nat.pow_le_pow_left hp3 3
        _ ≤ p ^ n.factorization p := Nat.pow_le_pow_right hpP.pos hge3
    exact ⟨ho, hge3, hge27⟩
