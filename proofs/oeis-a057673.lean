import OMAStatements.S_oeis_a057673

open OMA.S_oeis_a057673

private theorem a_eq_some_of_least {n p : ℕ} (hp : Qualifies n p)
    (hmin : ∀ q < p, ¬ Qualifies n q) : a n = some p := by
  classical
  have h : ∃ q, Qualifies n q := ⟨p, hp⟩
  rw [a, dif_pos h, (Nat.find_eq_iff h).2 ⟨hp, hmin⟩]

theorem OMA.solution : type_of% @OMA.S_oeis_a057673.main := by
  refine ⟨?_, ?_, ?_⟩
  · refine a_eq_some_of_least (by unfold Qualifies; decide) ?_
    intro q hq
    interval_cases q <;> (unfold Qualifies; decide)
  · refine a_eq_some_of_least (by unfold Qualifies; decide) ?_
    intro q hq
    interval_cases q <;> (unfold Qualifies; decide)
  · intro goldbach n hn
    have heven : Even (2 ^ n : ℕ) := Nat.even_pow.mpr ⟨by decide, by omega⟩
    have hpow : (2 : ℕ) ^ 2 ≤ 2 ^ n := pow_le_pow_right₀ (by decide) hn
    have hlarge : 2 < (2 : ℕ) ^ n := lt_of_lt_of_le (by decide) hpow
    obtain ⟨p, q, hp, hq, hsum⟩ := goldbach (2 ^ n) heven hlarge
    have hplt : p < (2 : ℕ) ^ n := by
      have hqpos := hq.pos
      omega
    have hpQualifies : Qualifies n p := by
      refine ⟨hp, ?_⟩
      rw [Nat.dist_eq_sub_of_le_right hplt.le, hsum, Nat.add_sub_cancel_left]
      exact hq
    classical
    have h : ∃ r, Qualifies n r := ⟨p, hpQualifies⟩
    refine ⟨Nat.find h, ?_, (Nat.find_min' h hpQualifies).trans_lt hplt⟩
    rw [a, dif_pos h]
