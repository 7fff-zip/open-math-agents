import OMAReductions.R_oeis_a347865_R1

namespace OMA.A347865H1

lemma thue (p : ℕ) [Fact p.Prime] (a : ZMod p) (ha : a * a = -2) :
    ∃ x y : ℤ, (x ≠ 0 ∨ y ≠ 0) ∧ x ^ 2 < p ∧ y ^ 2 < p ∧ (p : ℤ) ∣ x ^ 2 + 2 * y ^ 2 := by
  have hpr : p.Prime := Fact.out
  set m := Nat.sqrt p with hm
  have hmm : m * m < p := by
    have h1 : m * m ≤ p := Nat.sqrt_le p
    rcases lt_or_eq_of_le h1 with h | h
    · exact h
    · exfalso
      have hd : m ∣ p := ⟨m, h.symm⟩
      rcases (Nat.dvd_prime hpr).mp hd with h2 | h2
      · rw [h2] at h
        exact hpr.one_lt.ne' (by omega)
      · rw [h2] at h
        have := hpr.one_lt
        nlinarith
  have hcard : Fintype.card (ZMod p) < Fintype.card (Fin (m + 1) × Fin (m + 1)) := by
    rw [ZMod.card, Fintype.card_prod, Fintype.card_fin]
    exact Nat.lt_succ_sqrt p
  obtain ⟨⟨u1, v1⟩, ⟨u2, v2⟩, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun q : Fin (m + 1) × Fin (m + 1) =>
      ((q.1 : ℕ) : ZMod p) - a * ((q.2 : ℕ) : ZMod p)) hcard
  simp only at heq
  have hu1 := u1.isLt
  have hu2 := u2.isLt
  have hv1 := v1.isLt
  have hv2 := v2.isLt
  have hmmZ : (m : ℤ) * m < p := by exact_mod_cast hmm
  refine ⟨((u1 : ℕ) : ℤ) - ((u2 : ℕ) : ℤ), ((v1 : ℕ) : ℤ) - ((v2 : ℕ) : ℤ), ?_, ?_, ?_, ?_⟩
  · by_contra h
    simp only [not_or, not_not, sub_eq_zero, Nat.cast_inj] at h
    exact hne (Prod.ext (Fin.ext h.1) (Fin.ext h.2))
  · have a1 : ((u1 : ℕ) : ℤ) ≤ m := by omega
    have a2 : ((u2 : ℕ) : ℤ) ≤ m := by omega
    have a3 : (0 : ℤ) ≤ ((u1 : ℕ) : ℤ) := by omega
    have a4 : (0 : ℤ) ≤ ((u2 : ℕ) : ℤ) := by omega
    nlinarith
  · have a1 : ((v1 : ℕ) : ℤ) ≤ m := by omega
    have a2 : ((v2 : ℕ) : ℤ) ≤ m := by omega
    have a3 : (0 : ℤ) ≤ ((v1 : ℕ) : ℤ) := by omega
    have a4 : (0 : ℤ) ≤ ((v2 : ℕ) : ℤ) := by omega
    nlinarith
  · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    linear_combination
      (((u1 : ℕ) : ZMod p) - ((u2 : ℕ) : ZMod p) + a * (((v1 : ℕ) : ZMod p) - ((v2 : ℕ) : ZMod p))) * heq
      + (((v1 : ℕ) : ZMod p) - ((v2 : ℕ) : ZMod p)) ^ 2 * ha

end OMA.A347865H1

theorem OMA.solution : OMA.R_oeis_a347865_R1.H1 := by
  intro p hp hmod
  have := Fact.mk hp
  have hp2 : p ≠ 2 := by
    rintro rfl
    omega
  obtain ⟨r, hr⟩ := (ZMod.exists_sq_eq_neg_two_iff hp2).mpr hmod
  obtain ⟨x, y, hnz, hx, hy, k, hk⟩ := OMA.A347865H1.thue p r hr.symm
  have hpos : 0 < x ^ 2 + 2 * y ^ 2 := by
    rcases hnz with h | h
    · have := pow_pos (abs_pos.mpr h) 2
      rw [sq_abs] at this
      nlinarith [sq_nonneg y]
    · have := pow_pos (abs_pos.mpr h) 2
      rw [sq_abs] at this
      nlinarith [sq_nonneg x]
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have hk1 : 0 < k := by
    by_contra hk0
    rw [not_lt] at hk0
    nlinarith
  have hk3 : k < 3 := by
    by_contra hk0
    rw [not_lt] at hk0
    nlinarith
  interval_cases k
  · refine ⟨x.natAbs, y.natAbs, ?_⟩
    zify
    simp only [sq_abs]
    linarith
  · have hxe : Even x := by
      have : Even (x ^ 2) := ⟨p - y ^ 2, by linarith⟩
      exact (Int.even_pow.mp this).1
    obtain ⟨t, rfl⟩ := hxe
    refine ⟨y.natAbs, t.natAbs, ?_⟩
    zify
    simp only [sq_abs]
    nlinarith
