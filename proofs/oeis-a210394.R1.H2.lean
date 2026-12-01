import OMAReductions.R_oeis_a210394_R1

open OMA.S_oeis_a210394

namespace OMA.P_oeis_a210394_R1_H2

lemma S_succ (k : ℕ) : S (k + 1) = S k + Nat.nth Nat.Prime k :=
  Finset.sum_range_succ _ _

/-- Bertrand's postulate for consecutive primes: `p_(k+1) ≤ 2 p_k`. -/
lemma nth_succ_le_two_mul (k : ℕ) :
    Nat.nth Nat.Prime (k + 1) ≤ 2 * Nat.nth Nat.Prime k := by
  have hk0 : Nat.nth Nat.Prime k ≠ 0 := (Nat.prime_nth_prime k).ne_zero
  obtain ⟨p, hp, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul _ hk0
  by_contra h
  push Not at h
  have := Nat.le_nth_of_lt_nth_succ (lt_of_le_of_lt hle h) hp
  omega

/-- `p_k ≤ S k` for `k ≥ 2`: the next prime is at most the sum of all earlier ones. -/
lemma nth_le_S (k : ℕ) (hk : 2 ≤ k) : Nat.nth Nat.Prime k ≤ S k := by
  induction k, hk using Nat.le_induction with
  | base =>
    rw [OMA.R_oeis_a210394_R1.S_two, Nat.nth_prime_two_eq_five]
  | succ k hk ih =>
    rw [S_succ]
    have := nth_succ_le_two_mul k
    omega

/-- For `0 < a < c`, `a * c ∣ c!`. -/
lemma mul_dvd_factorial {a c : ℕ} (ha : 0 < a) (hac : a < c) : a * c ∣ c.factorial := by
  obtain ⟨d, rfl⟩ : ∃ d, c = d + 1 := ⟨c - 1, by omega⟩
  rw [Nat.factorial_succ, mul_comm (d + 1)]
  exact Nat.mul_dvd_mul_right (Nat.dvd_factorial ha (by omega)) _

end OMA.P_oeis_a210394_R1_H2

open OMA.P_oeis_a210394_R1_H2

theorem OMA.solution : OMA.R_oeis_a210394_R1.H2 := by
  intro n m hn hlt hle hnp
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hlt ⊢
  set N := S k with hN
  have hN10 : 10 ≤ N := by
    have := OMA.R_oeis_a210394_R1.S_mono (show 3 ≤ k by omega)
    rw [OMA.R_oeis_a210394_R1.S_three] at this
    exact this
  have hSn : S (k + 1) ≤ 2 * N := by
    rw [S_succ]
    have := nth_le_S k (by omega)
    omega
  have hm2 : 2 ≤ m := by omega
  set a := m.minFac with ha
  have hap : a.Prime := Nat.minFac_prime (by omega)
  have ha2 : 2 ≤ a := hap.two_le
  have hsq : a ^ 2 ≤ m := Nat.minFac_sq_le_self (by omega) hnp
  obtain ⟨b, hb⟩ : a ∣ m := Nat.minFac_dvd m
  have hab : a ≤ b := by
    by_contra h
    push Not at h
    have : a * b < a * a := Nat.mul_lt_mul_of_pos_left h (by omega)
    nlinarith
  have hbN : b ≤ N := by
    have : 2 * b ≤ a * b := Nat.mul_le_mul_right b ha2
    omega
  rcases lt_or_eq_of_le hab with h | h
  · rw [hb]
    exact (mul_dvd_factorial (by omega) h).trans (Nat.factorial_dvd_factorial hbN)
  · subst h
    have h2a : 2 * a ≤ N := by nlinarith
    rw [hb]
    have h1 : a * a ∣ a * (2 * a) := Nat.mul_dvd_mul_left a (Dvd.intro_left 2 rfl)
    exact h1.trans ((mul_dvd_factorial (by omega) (by omega)).trans
      (Nat.factorial_dvd_factorial h2a))
