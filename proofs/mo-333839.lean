import OMAStatements.S_mo_333839
import Mathlib

theorem OMA.S_cast {K : Type*} [Field K] (z : K) (hz : z ^ 2 = 2) (i : ℕ) :
    ((OMA.S_mo_333839.S i : ℤ) : K) = (3 + 2 * z) ^ (3 ^ i) + (3 - 2 * z) ^ (3 ^ i) := by
  induction i with
  | zero =>
    simp only [OMA.S_mo_333839.S, pow_zero, pow_one]
    push_cast
    ring
  | succ i ih =>
    have hab : (3 + 2 * z) ^ (3 ^ i) * (3 - 2 * z) ^ (3 ^ i) = 1 := by
      rw [← mul_pow]
      have h1 : (3 + 2 * z) * (3 - 2 * z) = 1 := by linear_combination (-4) * hz
      rw [h1, one_pow]
    simp only [OMA.S_mo_333839.S]
    push_cast
    rw [ih, pow_succ 3 i, pow_mul, pow_mul]
    linear_combination (3 * ((3 + 2 * z) ^ (3 ^ i) + (3 - 2 * z) ^ (3 ^ i))) * hab

theorem OMA.odd_case (m N : ℕ) (hN : N + 1 = 4 * 3 ^ (m + 1))
    (hs : (N : ℤ) ∣ OMA.S_mo_333839.S m ^ 2 - 3) : N.Prime := by
  by_contra hnp
  have h3pos : 0 < 3 ^ m := by positivity
  have hpow : 3 ^ (m + 1) = 3 * 3 ^ m := by ring
  have hNpos : 0 < N := by omega
  have hN1 : N ≠ 1 := by omega
  have hq : (N.minFac).Prime := Nat.minFac_prime hN1
  have hqN : N.minFac ∣ N := Nat.minFac_dvd N
  have hq2 : N.minFac ^ 2 ≤ N := Nat.minFac_sq_le_self hNpos hnp
  generalize N.minFac = q at hq hqN hq2
  have : Fact q.Prime := ⟨hq⟩
  have hqn2 : ¬ (q ∣ 2) := by
    intro h
    have h2N : 2 ∣ N := by
      rw [(Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h] at hqN
      exact hqN
    omega
  have hqn3 : ¬ (q ∣ 3) := by
    intro h
    have h3N : 3 ∣ N := by
      rw [(Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp h] at hqN
      exact hqN
    omega
  obtain ⟨z, hz⟩ : ∃ z : AlgebraicClosure (ZMod q), z ^ 2 = 2 :=
    IsAlgClosed.exists_pow_nat_eq 2 (by norm_num)
  have h2K : (2 : AlgebraicClosure (ZMod q)) ≠ 0 := by
    intro h
    apply hqn2
    have hc : ((2 : ℕ) : AlgebraicClosure (ZMod q)) = 0 := by exact_mod_cast h
    exact (CharP.cast_eq_zero_iff (AlgebraicClosure (ZMod q)) q 2).mp hc
  have h3K : (3 : AlgebraicClosure (ZMod q)) ≠ 0 := by
    intro h
    apply hqn3
    have hc : ((3 : ℕ) : AlgebraicClosure (ZMod q)) = 0 := by exact_mod_cast h
    exact (CharP.cast_eq_zero_iff (AlgebraicClosure (ZMod q)) q 3).mp hc
  have hsK : ((OMA.S_mo_333839.S m : ℤ) : AlgebraicClosure (ZMod q)) ^ 2 = 3 := by
    have hd : (q : ℤ) ∣ OMA.S_mo_333839.S m ^ 2 - 3 :=
      dvd_trans (Int.natCast_dvd_natCast.mpr hqN) hs
    have h0 := (CharP.intCast_eq_zero_iff (AlgebraicClosure (ZMod q)) q _).mpr hd
    push_cast at h0
    linear_combination h0
  rw [OMA.S_cast z hz m] at hsK
  have hab : (3 + 2 * z) ^ (3 ^ m) * (3 - 2 * z) ^ (3 ^ m) = 1 := by
    rw [← mul_pow]
    have h1 : (3 + 2 * z) * (3 - 2 * z) = 1 := by linear_combination (-4) * hz
    rw [h1, one_pow]
  generalize ha : (3 + 2 * z) ^ (3 ^ m) = a at hsK hab
  generalize (3 - 2 * z) ^ (3 ^ m) = b at hsK hab
  have h1 : a ^ 4 - a ^ 2 + 1 = 0 := by
    linear_combination a ^ 2 * hsK - (2 * a ^ 2 + 1 + a * b) * hab
  have h6 : a ^ 6 = -1 := by linear_combination (a ^ 2 + 1) * h1
  have h12 : a ^ 12 = 1 := by linear_combination (a ^ 6 - 1) * h6
  have h4 : a ^ 4 ≠ 1 := by
    intro h
    apply h3K
    linear_combination (-(a ^ 2 + 1)) * h + (a ^ 2 + 2) * h1
  have h6n : a ^ 6 ≠ 1 := by
    intro h
    apply h2K
    rw [h6] at h
    linear_combination (-1) * h
  have hord : orderOf (3 + 2 * z) = 4 * 3 ^ (m + 1) := by
    apply orderOf_eq_of_pow_and_pow_div_prime (by positivity)
    · have e : 4 * 3 ^ (m + 1) = 3 ^ m * 12 := by ring
      rw [e, pow_mul, ha]
      exact h12
    · intro p hp hpd
      have hp23 : p = 2 ∨ p = 3 := by
        rcases (Nat.Prime.dvd_mul hp).mp hpd with h | h
        · left
          have h22 : p ∣ 2 ^ 2 := by norm_num; exact h
          exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h22)
        · right
          exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp (hp.dvd_of_dvd_pow h)
      rcases hp23 with rfl | rfl
      · have e : 4 * 3 ^ (m + 1) / 2 = 3 ^ m * 6 := by
          rw [show 4 * 3 ^ (m + 1) = (3 ^ m * 6) * 2 by ring]
          exact Nat.mul_div_cancel _ (by norm_num)
        rw [e, pow_mul, ha]
        exact h6n
      · have e : 4 * 3 ^ (m + 1) / 3 = 3 ^ m * 4 := by
          rw [show 4 * 3 ^ (m + 1) = (3 ^ m * 4) * 3 by ring]
          exact Nat.mul_div_cancel _ (by norm_num)
        rw [e, pow_mul, ha]
        exact h4
  have hF2 : (2 : AlgebraicClosure (ZMod q)) ^ q = 2 := by
    have h := congrArg (algebraMap (ZMod q) (AlgebraicClosure (ZMod q))) (ZMod.pow_card (2 : ZMod q))
    rw [map_pow, map_ofNat] at h
    exact h
  have hF3 : (3 : AlgebraicClosure (ZMod q)) ^ q = 3 := by
    have h := congrArg (algebraMap (ZMod q) (AlgebraicClosure (ZMod q))) (ZMod.pow_card (3 : ZMod q))
    rw [map_pow, map_ofNat] at h
    exact h
  have hzq : z ^ q = z ∨ z ^ q = -z := by
    have h : (z ^ q) ^ 2 = z ^ 2 := by
      rw [← pow_mul, mul_comm, pow_mul, hz, hF2]
    exact sq_eq_sq_iff_eq_or_eq_neg.mp h
  have hw0 : (3 + 2 * z) ≠ 0 := by
    intro h
    have h1 : (3 + 2 * z) * (3 - 2 * z) = 1 := by linear_combination (-4) * hz
    rw [h, zero_mul] at h1
    exact zero_ne_one h1
  have hp1 : (3 + 2 * z) ^ q = 3 + 2 * z ^ q := by
    rw [add_pow_char, mul_pow, hF2, hF3]
  have hp2 : (3 - 2 * z) ^ q = 3 - 2 * z ^ q := by
    rw [sub_pow_char, mul_pow, hF2, hF3]
  have hwq2 : (3 + 2 * z) ^ (q ^ 2) = 3 + 2 * z := by
    rw [pow_two, pow_mul]
    rcases hzq with h | h
    · rw [hp1, h, hp1, h]
    · rw [hp1, h]
      have e : (3 + 2 * -z) = 3 - 2 * z := by ring
      rw [e, hp2, h]
      ring
  have hqq : 4 ≤ q ^ 2 := by
    have := Nat.pow_le_pow_left hq.two_le 2
    omega
  have hone : (3 + 2 * z) ^ (q ^ 2 - 1) = 1 := by
    have h : (3 + 2 * z) ^ (q ^ 2 - 1) * (3 + 2 * z) = 1 * (3 + 2 * z) := by
      rw [← pow_succ, one_mul]
      have e : q ^ 2 - 1 + 1 = q ^ 2 := by omega
      rw [e, hwq2]
    exact mul_right_cancel₀ hw0 h
  have hdvd : 4 * 3 ^ (m + 1) ∣ q ^ 2 - 1 := by
    rw [← hord]
    exact orderOf_dvd_of_pow_eq_one hone
  have hle := Nat.le_of_dvd (by omega) hdvd
  omega

theorem OMA.solution : type_of% @OMA.S_mo_333839.main := by
  intro n hn h
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at h ⊢
  have hSn : OMA.S_mo_333839.S (m + 1) =
      OMA.S_mo_333839.S m ^ 3 - 3 * OMA.S_mo_333839.S m := rfl
  have h3pos : 0 < 3 ^ (m + 1) := by positivity
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N + 1 = 4 * 3 ^ (m + 1) := ⟨4 * 3 ^ (m + 1) - 1, by omega⟩
  have hNnat : 4 * 3 ^ (m + 1) - 1 = N := by omega
  have hNZ : (4 * 3 ^ (m + 1) - 1 : ℤ) = (N : ℤ) := by
    have := congrArg (Nat.cast : ℕ → ℤ) hN
    push_cast at this
    linarith
  rw [hNnat, hNZ, hSn]
  rw [hNZ] at h
  have hodd := OMA.odd_case m N hN
  generalize OMA.S_mo_333839.S m = s at h hodd ⊢
  have hsq : (N : ℤ) ∣ (2 * 3 ^ ((m + 1 + 1) / 2)) ^ 2 - s ^ 2 := by
    rcases h with h | h
    · exact Int.modEq_iff_dvd.mp (h.pow 2)
    · have := Int.modEq_iff_dvd.mp (h.pow 2)
      rwa [neg_sq] at this
  rcases Nat.even_or_odd (m + 1) with ⟨k, hk⟩ | ⟨k, hk⟩
  · -- even case: N is composite and does not divide S n
    have hc : (m + 1 + 1) / 2 = k := by omega
    rw [hc] at hsq h
    have hkpos : 1 ≤ k := by omega
    have h3k : 3 ≤ 3 ^ k := by
      calc 3 = 3 ^ 1 := by norm_num
        _ ≤ 3 ^ k := Nat.pow_le_pow_right (by norm_num) hkpos
    have hNk : N + 1 = 4 * (3 ^ k) ^ 2 := by
      rw [hN, hk, ← two_mul, mul_comm 2 k, pow_mul]
    have hnotprime : ¬ N.Prime := by
      obtain ⟨u, hu⟩ : ∃ u, 2 * 3 ^ k = u + 2 := ⟨2 * 3 ^ k - 2, by omega⟩
      have h4 : N + 1 = (u + 2) ^ 2 := by rw [hNk, ← hu]; ring
      have hprod : N = (u + 1) * (u + 3) := by
        have e : (u + 2) ^ 2 = (u + 1) * (u + 3) + 1 := by ring
        omega
      rw [hprod]
      exact Nat.not_prime_mul (by omega) (by omega)
    have hnotdvd : ¬ ((N : ℤ) ∣ s ^ 3 - 3 * s) := by
      intro hd
      have hNkZ : (N : ℤ) + 1 = 4 * (3 ^ k) ^ 2 := by exact_mod_cast hNk
      have h3kZ : (3 : ℤ) ≤ 3 ^ k := by exact_mod_cast h3k
      have h2c : (N : ℤ) ∣ 4 * 3 ^ k := by
        obtain ⟨e1, he1⟩ := hsq
        obtain ⟨e2, he2⟩ := hd
        rcases h with h | h
        · obtain ⟨e3, he3⟩ := Int.modEq_iff_dvd.mp h
          refine ⟨2 * e3 + s - s * e1 - e2, ?_⟩
          linear_combination 2 * he3 - he2 - s * he1 - s * hNkZ
        · obtain ⟨e3, he3⟩ := Int.modEq_iff_dvd.mp h
          refine ⟨-(2 * e3 + s - s * e1 - e2), ?_⟩
          linear_combination (-2) * he3 + he2 + s * he1 + s * hNkZ
      have hle := Int.le_of_dvd (by positivity) h2c
      have hmul : (3 : ℤ) ^ k * 3 ≤ 3 ^ k * 3 ^ k :=
        mul_le_mul_of_nonneg_left h3kZ (by positivity)
      nlinarith
    exact ⟨fun hp => absurd hp hnotprime, fun hd => absurd hd hnotdvd⟩
  · -- odd case: both sides hold
    have hc : (m + 1 + 1) / 2 = k + 1 := by omega
    rw [hc] at hsq h
    have hm : m = 2 * k := by omega
    have hNkZ : (N : ℤ) + 1 = 4 * 3 ^ (2 * k + 1) := by
      have := congrArg (Nat.cast : ℕ → ℤ) hN
      push_cast at this
      rw [hm] at this
      exact this
    have hs3 : (N : ℤ) ∣ s ^ 2 - 3 := by
      obtain ⟨e1, he1⟩ := hsq
      refine ⟨3 - e1, ?_⟩
      have e : ((2 : ℤ) * 3 ^ (k + 1)) ^ 2 = 3 * (4 * 3 ^ (2 * k + 1)) := by ring
      linear_combination (-1) * he1 + e - 3 * hNkZ
    have hdv : (N : ℤ) ∣ s ^ 3 - 3 * s := by
      have e : s ^ 3 - 3 * s = s * (s ^ 2 - 3) := by ring
      rw [e]
      exact Dvd.dvd.mul_left hs3 s
    exact ⟨fun _ => hdv, fun _ => hodd hs3⟩
