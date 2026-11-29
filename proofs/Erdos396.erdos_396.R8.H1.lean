import OMAReductions.R_Erdos396_erdos_396_R8
import Mathlib

-- Step Erdos396.erdos_396.R8.H1: hypothesis H1 of reduction Erdos396.erdos_396.R8
-- Credit: @futurum-dev

/-! First part: if p > 2k divides n - i (i <= k) and 2n < p^2, then by Kummer p does not divide C(2n, n):
a carry position j >= 2 is impossible since p^j > 2n, and j = 1 needs p <= 2 (n mod p) = 2 i <= 2 k.
Second part: compare valuations prime by prime; for the remaining primes the valuation of the falling
factorial is zero. -/

theorem kummer_carry_aux (q p : ℕ) (hp : p.Prime) (hdvd : p ∣ q.centralBinom) :
    ∃ j : ℕ, 1 ≤ j ∧ p ^ j ≤ 2 * (q % p ^ j) := by
  have key := Nat.factorization_choose' (p := p) (n := q) (k := q)
    (b := Nat.log p (q + q) + 1) hp (by omega)
  have hpos : 0 < ((q + q).choose q).factorization p := by
    have h1 : 0 < q.centralBinom.factorization p :=
      hp.factorization_pos_of_dvd (Nat.centralBinom_ne_zero q) hdvd
    rwa [Nat.centralBinom_eq_two_mul_choose, show 2 * q = q + q from two_mul q] at h1
  rw [key] at hpos
  obtain ⟨j, hj⟩ := Finset.card_pos.mp hpos
  rw [Finset.mem_filter, Finset.mem_Ico] at hj
  exact ⟨j, hj.1.1, by omega⟩

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R8.H1 := by
  intro k n hkn
  have hd0 : n.descFactorial (k + 1) ≠ 0 := by
    rw [Ne, Nat.descFactorial_eq_zero_iff_lt]
    omega
  constructor
  · intro hdvd p hp hpk hpD
    by_contra hlt
    push_neg at hlt
    have hpC : p ∣ n.centralBinom := dvd_trans hpD hdvd
    rw [Nat.descFactorial_eq_prod_range] at hpD
    obtain ⟨i, hi, hpi⟩ := (Prime.dvd_finset_prod_iff hp.prime _).mp hpD
    have hi' := Finset.mem_range.mp hi
    obtain ⟨j, hj1, hj⟩ := kummer_carry_aux n p hp hpC
    rcases Nat.lt_or_ge j 2 with h | h
    · have hj' : j = 1 := by omega
      subst hj'
      rw [pow_one] at hj
      have hmod : n % p = i := by
        obtain ⟨c, hc⟩ := hpi
        have e : n = i + p * c := by omega
        rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      omega
    · have h1 : p ^ 2 ≤ p ^ j := Nat.pow_le_pow_right hp.pos h
      have h2 : n % p ^ j ≤ n := Nat.mod_le _ _
      omega
  · intro hsmall hlarge
    rw [← Nat.factorization_le_iff_dvd hd0 (Nat.centralBinom_ne_zero n)]
    intro p
    by_cases hp : p.Prime
    swap
    · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
      exact Nat.zero_le _
    by_cases hc : p ≤ 2 * k ∨ p ^ 2 ≤ 2 * n
    · exact hsmall p hp hc
    · push_neg at hc
      rw [Nat.factorization_eq_zero_of_not_dvd (hlarge p hp hc.1 hc.2)]
      exact Nat.zero_le _
