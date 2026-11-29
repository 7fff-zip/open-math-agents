import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R1_H2_R1

-- Step Erdos1052.erdos_1052.R2.H2.R1.H2.R3.H2.R1.H2.R1.H1: q | 2^a+1 exactly for odd multiples of half the order of 2 mod q; lifting the exponent for X^m+1 with m odd

namespace OMA.P_Erdos1052_seedorder

-- q | 2^a + 1 exactly when a is an odd multiple of half the order of 2 modulo q.
theorem part1 : ∀ q a₁ : ℕ, q.Prime → q ≠ 2 → q ∣ 2 ^ a₁ + 1 →
    ∃ d₀ : ℕ, 1 ≤ d₀ ∧ q ∣ 2 ^ d₀ + 1 ∧
      ∀ a : ℕ, q ∣ 2 ^ a + 1 ↔ ∃ m : ℕ, Odd m ∧ a = d₀ * m := by
  intro q a₁ hq hq2 hd
  haveI : Fact q.Prime := ⟨hq⟩
  have conv : ∀ a : ℕ, q ∣ 2 ^ a + 1 ↔ (2 : ZMod q) ^ a = -1 := by
    intro a
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    exact add_eq_zero_iff_eq_neg
  have hne : (1 : ZMod q) ≠ -1 := by
    intro h
    have h4 : (1 : ZMod q) + 1 = 0 := by
      nth_rewrite 1 [h]
      norm_num
    have h2 : (2 : ZMod q) = 0 := by
      rw [← h4]
      norm_num
    have h2' : ((2 : ℕ) : ZMod q) = 0 := by
      push_cast
      exact h2
    have h5 := Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff 2 q).mp h2')
    have h6 := hq.two_le
    omega
  have h1 := (conv a₁).mp hd
  have ha₁ : a₁ ≠ 0 := by
    rintro rfl
    rw [pow_zero] at h1
    exact hne h1
  have hone : (2 : ZMod q) ^ (2 * a₁) = 1 := by
    rw [mul_comm, pow_mul, h1]
    norm_num
  have hdvd : orderOf (2 : ZMod q) ∣ 2 * a₁ := orderOf_dvd_of_pow_eq_one hone
  have hnd : ¬ orderOf (2 : ZMod q) ∣ a₁ := by
    intro h
    have h' := orderOf_dvd_iff_pow_eq_one.mp h
    rw [h1] at h'
    exact hne h'.symm
  have ho0 : orderOf (2 : ZMod q) ≠ 0 := by
    intro h0
    rw [h0] at hdvd
    have := Nat.eq_zero_of_zero_dvd hdvd
    omega
  have hev : Even (orderOf (2 : ZMod q)) := by
    rcases Nat.even_or_odd (orderOf (2 : ZMod q)) with he | ho
    · exact he
    · have hmod := Nat.odd_iff.mp ho
      have hcop : Nat.Coprime 2 (orderOf (2 : ZMod q)) :=
        (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega)
      exact absurd ((Nat.Coprime.dvd_mul_left hcop.symm).mp hdvd) hnd
  obtain ⟨d, hod⟩ := hev
  have hpo := pow_orderOf_eq_one (2 : ZMod q)
  have hd1 : 1 ≤ d := by omega
  have hdm : (2 : ZMod q) ^ d = -1 := by
    have hsq : (2 : ZMod q) ^ d * (2 : ZMod q) ^ d = 1 := by
      rw [← pow_add, ← hod]
      exact hpo
    rcases mul_self_eq_one_iff.mp hsq with h | h
    · exfalso
      have h' := Nat.le_of_dvd (by omega) (orderOf_dvd_of_pow_eq_one h)
      omega
    · exact h
  refine ⟨d, hd1, (conv d).mpr hdm, ?_⟩
  intro a
  rw [conv]
  constructor
  · intro ha
    have hone' : (2 : ZMod q) ^ (2 * a) = 1 := by
      rw [mul_comm, pow_mul, ha]
      norm_num
    obtain ⟨c, hc⟩ := orderOf_dvd_of_pow_eq_one hone'
    rw [hod] at hc
    have hac : a = d * c := Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 2) (by rw [hc]; ring)
    refine ⟨c, ?_, hac⟩
    rcases Nat.even_or_odd c with ⟨k, hk⟩ | ho
    · exfalso
      have h1' : (2 : ZMod q) ^ a = 1 := by
        rw [hac, hk, show d * (k + k) = (d + d) * k by ring, pow_mul, ← hod, hpo, one_pow]
      rw [ha] at h1'
      exact hne h1'.symm
    · exact ho
  · rintro ⟨m, hm, rfl⟩
    rw [pow_mul, hdm, hm.neg_one_pow]

-- Lifting the exponent for X^m + 1 with m odd.
theorem part2 : ∀ p X m : ℕ, p.Prime → p ≠ 2 → 0 < X → p ∣ X + 1 → Odd m →
    (X ^ m + 1).factorization p = (X + 1).factorization p + m.factorization p := by
  intro p X m hp hp2 _ hd hm
  haveI : Fact p.Prime := ⟨hp⟩
  have hx : ¬ p ∣ X := by
    intro h
    have h1 := (Nat.dvd_add_right h).mp hd
    exact hp.one_lt.ne' (Nat.dvd_one.mp h1)
  have hl := padicValNat.pow_add_pow (p := p) (x := X) (y := 1) (hp.odd_of_ne_two hp2) hd hx hm
  rw [one_pow] at hl
  rw [Nat.factorization_def _ hp, Nat.factorization_def _ hp, Nat.factorization_def _ hp]
  exact hl

theorem step : (∀ q a₁ : ℕ, q.Prime → q ≠ 2 → q ∣ 2 ^ a₁ + 1 →
    ∃ d₀ : ℕ, 1 ≤ d₀ ∧ q ∣ 2 ^ d₀ + 1 ∧
      ∀ a : ℕ, q ∣ 2 ^ a + 1 ↔ ∃ m : ℕ, Odd m ∧ a = d₀ * m) ∧
  (∀ p X m : ℕ, p.Prime → p ≠ 2 → 0 < X → p ∣ X + 1 → Odd m →
    (X ^ m + 1).factorization p = (X + 1).factorization p + m.factorization p) :=
  ⟨part1, part2⟩

end OMA.P_Erdos1052_seedorder

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R1_H2_R1.H1 :=
  OMA.P_Erdos1052_seedorder.step
