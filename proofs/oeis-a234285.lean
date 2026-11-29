import OMAStatements.S_oeis_a234285

/-! Claim 4 fails for `r = 509202`: if `q + 509203 = 2^k` with `q` prime, then `2^k` modulo
`5592405 ∣ 2^24 - 1` forces one of `3, 5, 7, 13, 17, 241` to divide `q`, so `q ≤ 241`,
but no power of two lies in `[509205, 509444]`. -/

open OMA.S_oeis_a234285 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a234285.main) := by
  intro H
  obtain ⟨k, q, hq, -, hqk⟩ := H.2.2.2.1 509202 (even_iff_two_dvd.2 (by norm_num))
  have hq' : q + 509203 = 2 ^ k := by zify; linarith
  have hmod : 2 ^ k ≡ 2 ^ (k % 24) [MOD 5592405] := by
    have h2 := ((by decide : 2 ^ 24 ≡ 1 [MOD 5592405]).pow (k / 24)).mul_right (2 ^ (k % 24))
    rwa [one_pow, one_mul, ← pow_mul, ← pow_add, Nat.div_add_mod] at h2
  obtain ⟨p, -, hp1, hp241, hpN, hc⟩ : ∃ p ∈ [3, 5, 7, 13, 17, 241], 1 < p ∧ p ≤ 241 ∧
      p ∣ 5592405 ∧ 2 ^ (k % 24) % p = 509203 % p :=
    (by decide : ∀ t < 24, ∃ p ∈ [3, 5, 7, 13, 17, 241], 1 < p ∧ p ≤ 241 ∧ p ∣ 5592405 ∧
      2 ^ t % p = 509203 % p) _ (Nat.mod_lt _ (by norm_num))
  have := hmod.of_dvd hpN
  rw [← hq'] at this
  have hpq : p ∣ q :=
    Nat.modEq_zero_iff_dvd.1 (Nat.ModEq.add_right_cancel' 509203 (by simpa using this.trans hc))
  rcases hq.eq_one_or_self_of_dvd p hpq with h | h
  · omega
  rcases Nat.lt_or_ge k 19 with hk | hk
  · have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (by omega : k ≤ 18)
    omega
  · have := Nat.pow_le_pow_right (by norm_num : 0 < 2) hk
    omega
