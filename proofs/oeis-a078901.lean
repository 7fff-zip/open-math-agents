import OMAStatements.S_oeis_a078901

open OMA.S_oeis_a078901

private theorem coprime_of_index_lt (k m n : ℕ) (hmn : m < n) :
    Nat.Coprime (genFermat k m) (genFermat k n) := by
  by_contra bad
  obtain ⟨p, hp, hpm, hpn⟩ := Nat.Prime.not_coprime_iff_dvd.mp bad
  have : Fact p.Prime := ⟨hp⟩
  have two_ne : (2 : ZMod p) ≠ 0 := by
    intro h
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h
    have hp_le := Nat.le_of_dvd (by decide : 0 < 2) hd
    have hp_ge := hp.two_le
    have hp_eq : p = 2 := by omega
    rw [hp_eq, ← even_iff_two_dvd, genFermat, Nat.even_add',
      Nat.odd_pow_iff (by positivity), Nat.odd_pow_iff (by positivity),
      Nat.odd_add_one] at hpm
    tauto
  have hz (i : ℕ) (h : p ∣ genFermat k i) :
      ((k : ZMod p) + 1) ^ (2 ^ i) + (k : ZMod p) ^ (2 ^ i) = 0 := by
    simpa [genFermat] using (ZMod.natCast_eq_zero_iff _ _).2 h
  have hm := hz m hpm
  have hn := hz n hpn
  have hk : (k : ZMod p) ≠ 0 := by
    intro h
    simp [h] at hm
  have opposite := eq_neg_of_add_eq_zero_left hm
  obtain ⟨d, rfl⟩ : ∃ d, n = m + 1 + d := ⟨n - (m + 1), by omega⟩
  have same : ((k : ZMod p) + 1) ^ (2 ^ (m + 1 + d)) =
      (k : ZMod p) ^ (2 ^ (m + 1 + d)) := by
    simp only [pow_add 2 (m + 1) d, pow_succ 2 m, pow_mul, opposite, even_two.neg_pow]
  rw [same, ← two_mul] at hn
  exact (mul_ne_zero two_ne (pow_ne_zero _ hk)) hn

theorem OMA.solution : type_of% @OMA.S_oeis_a078901.main := by
  constructor
  · intro k _ m n _ _ h
    rcases lt_or_gt_of_ne h with hlt | hgt
    · exact coprime_of_index_lt k m n hlt
    · exact (coprime_of_index_lt k n m hgt).symm
  · refine ⟨113, 2, by decide, by decide, ?_⟩
    intro h
    have hu := h 17 (by decide : 17 * 17 ∣ genFermat 113 2)
    norm_num at hu
