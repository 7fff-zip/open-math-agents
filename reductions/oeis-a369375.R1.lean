import OMAStatements.S_oeis_a369375

/-!
# Fermat divisors and two residual classes for A369375

Write T = 2^n. A necessary condition for |2^(T-1) - 1 - 2^m| to be prime
is m + 1 = T*k with k ≥ 2. Otherwise a Fermat number associated to the
2-adic valuation of m+1 is a proper divisor, or the absolute difference is 1.
For even n, multiples of 3 among those k give a factor 13. For odd n,
k congruent to 2 modulo 3 gives a factor 7. These exclusions apply also
when m exceeds T-1, beyond the positive-difference case in the OEIS entry.

The Fermat-divisor argument follows the method of Schinzel and Crocker for
positive differences (R. Crocker, Pacific J. Math. 36 (1971), Lemma I,
https://doi.org/10.2140/pjm.1971.36.103).
Source: https://oeis.org/A369375
Credit: @Lomchat
-/

namespace OMA.R_oeis_a369375_R1

open OMA.S_oeis_a369375

private lemma fermat_divisor (r n m u : ℕ) (hr : r < n)
    (hodd : Odd u) (hm : m + 1 = 2 ^ r * u) :
    (2 ^ (2 ^ r) + 1 : ℕ) ∣ ((2 : ℤ) ^ (2 ^ n - 1) - 1 - 2 ^ m).natAbs := by
  let q := 2 ^ (2 ^ r) + 1
  have hx : (2 : ZMod q) ^ (2 ^ r) = -1 := by
    apply eq_neg_of_add_eq_zero_left
    have h := ZMod.natCast_self q
    change ((2 ^ (2 ^ r) + 1 : ℕ) : ZMod q) = 0 at h
    push_cast at h
    exact h
  have hleft : (2 : ZMod q) ^ (2 ^ n) = 1 := by
    obtain ⟨k, hk⟩ := Nat.pow_dvd_pow 2 (show r + 1 ≤ n from hr)
    rw [hk, pow_succ, pow_mul, pow_mul, hx]
    norm_num
  have hright : (2 : ZMod q) ^ (m + 1) = -1 := by
    rw [hm, pow_mul, hx, hodd.neg_one_pow]
  have hn : 2 ^ n - 1 + 1 = 2 ^ n := Nat.sub_add_cancel (Nat.two_pow_pos _)
  have hz : 2 * ((2 : ZMod q) ^ (2 ^ n - 1) - 1 - 2 ^ m) = 0 := by
    rw [← hn, pow_succ] at hleft
    rw [pow_succ] at hright
    linear_combination hleft - hright
  have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd
    (2 * ((2 : ℤ) ^ (2 ^ n - 1) - 1 - 2 ^ m)) q).mp (by push_cast; exact hz)
  have ha := Int.natAbs_dvd_natAbs.mpr hd
  rw [Int.natAbs_mul] at ha
  have hq : q.Coprime 2 := Nat.coprime_two_right.mpr (by
    dsimp [q]
    have h := (even_two : Even (2 : ℕ)).pow_of_ne_zero (show 2 ^ r ≠ 0 by positivity)
    exact h.add_odd odd_one)
  exact hq.dvd_of_dvd_mul_left ha

private lemma proper_size (n m r : ℕ) (hn : 5 < n) (hr : r < n)
    (hne : m ≠ 2 ^ n - 1) :
    2 ^ (2 ^ r) + 1 < ((2 : ℤ) ^ (2 ^ n - 1) - 1 - 2 ^ m).natAbs := by
  have hn64 : 64 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide : 0 < 2) hn
  have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) (show r + 1 ≤ n from hr)
  rw [pow_succ] at hpow
  have hbound : (2 : ℤ) ^ (2 ^ r + 3) ≤ 2 ^ (2 ^ n - 1) :=
    pow_le_pow_right₀ (by decide) (by omega)
  rw [pow_add] at hbound
  have hpos : 1 ≤ (2 : ℤ) ^ (2 ^ r) := one_le_pow₀ (by decide)
  suffices h : (2 : ℤ) ^ (2 ^ r) + 1 < |(2 : ℤ) ^ (2 ^ n - 1) - 1 - 2 ^ m| by
    rw [← Int.natCast_natAbs] at h
    exact_mod_cast h
  rcases lt_or_gt_of_ne hne with hlo | hhi
  · have h := pow_le_pow_right₀ (by decide : (1 : ℤ) ≤ 2) (show m + 1 ≤ 2 ^ n - 1 from hlo)
    rw [pow_succ] at h
    have hpos' := le_abs_self ((2 : ℤ) ^ (2 ^ n - 1) - 1 - 2 ^ m)
    norm_num at hbound
    omega
  · have h := pow_le_pow_right₀ (by decide : (1 : ℤ) ≤ 2) (show 2 ^ n - 1 + 1 ≤ m from hhi)
    rw [pow_succ] at h
    have hneg := neg_le_abs ((2 : ℤ) ^ (2 ^ n - 1) - 1 - 2 ^ m)
    norm_num at hbound
    omega

private theorem exclusion (n m : ℕ) (hn : 5 < n) (h : ¬ 2 ^ n ∣ m + 1) :
    ¬ (((2 : ℤ) ^ (2 ^ n - 1) - 1 - 2 ^ m).natAbs).Prime := by
  obtain ⟨r,u,ho,hu⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.succ_ne_zero m)
  have hr : r < n := by
    by_contra! hr
    exact h ((Nat.pow_dvd_pow 2 hr).trans ⟨u,hu⟩)
  have hne : m ≠ 2 ^ n - 1 := by
    rintro rfl
    exact h (by rw [Nat.sub_add_cancel (Nat.two_pow_pos _)])
  apply Nat.not_prime_of_dvd_of_lt (fermat_divisor r n m u hr ho hu)
  · have : 0 < 2 ^ (2 ^ r) := by positivity
    omega
  · exact proper_size n m r hn hr hne

private lemma pow_eq_of_period {R : Type*} [Monoid R] (a : R) {period exponent : ℕ}
    (h : a ^ period = 1) : a ^ exponent = a ^ (exponent % period) := by
  calc
    a ^ exponent = a ^ (exponent % period + period * (exponent / period)) := by
      rw [Nat.mod_add_div]
    _ = a ^ (exponent % period) := by rw [pow_add, pow_mul, h, one_pow, mul_one]

private theorem thirteen_dvd_gap_of_even (n m : ℕ) (hn : 6 ≤ n) (he : Even n) (hm : m % 12 = 11) :
    13 ∣ ((2 : ℤ) ^ (2 ^ n - 1) - 1 - 2 ^ m).natAbs := by
  have hmod : 2 ^ n % 12 = 4 := by
    obtain ⟨k, hk⟩ := he
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [hk, show j + 1 + (j + 1) = 2 + 2 * j by omega]
    clear hk
    induction j with
    | zero => decide
    | succ j ih =>
      rw [show 2 + 2 * (j + 1) = (2 + 2 * j) + 2 by omega, pow_add, Nat.mul_mod, ih]
      decide
  have hpred : (2 ^ n - 1) % 12 = 3 := by have := Nat.two_pow_pos n; omega
  have hp : (2 : ZMod 13) ^ 12 = 1 := by decide
  change (13 : ℤ).natAbs ∣ _
  apply Int.natAbs_dvd_natAbs.mpr
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 13).mp
  push_cast
  rw [pow_eq_of_period 2 hp (exponent := 2 ^ n - 1), hpred,
    pow_eq_of_period 2 hp (exponent := m), hm]
  decide

private lemma odd_power_mod_three (n : ℕ) (hn : Odd n) : 2 ^ n % 3 = 2 := by
  obtain ⟨j, hj⟩ := hn
  rw [hj]
  clear hj
  induction j with
  | zero => decide
  | succ j ih =>
    rw [show 2 * (j + 1) + 1 = (2 * j + 1) + 2 by omega, pow_add, Nat.mul_mod, ih]
    decide

private theorem seven_dvd_gap_of_odd (n m : ℕ) (hn : Odd n) (hm : m % 3 = 0) :
    7 ∣ ((2 : ℤ) ^ (2 ^ n - 1) - 1 - 2 ^ m).natAbs := by
  have hmod := odd_power_mod_three n hn
  have hpred : (2 ^ n - 1) % 3 = 1 := by have := Nat.two_pow_pos n; omega
  have hp : (2 : ZMod 7) ^ 3 = 1 := by decide
  change (7 : ℤ).natAbs ∣ _
  apply Int.natAbs_dvd_natAbs.mpr
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mp
  push_cast
  rw [pow_eq_of_period 2 hp (exponent := 2 ^ n - 1), hpred,
    pow_eq_of_period 2 hp (exponent := m), hm]
  decide

/-- Necessary conditions for a prime absolute difference, on either side of the Mersenne number. -/
theorem prime_exponent (n m : ℕ) (hn : 5 < n) (hprime : (D n m).Prime) :
    ∃ k : ℕ, m + 1 = 2 ^ n * k ∧ 2 ≤ k ∧
      ((Even n ∧ k % 3 ≠ 0) ∨ (Odd n ∧ k % 3 ≠ 2)) := by
  by_cases hd : 2 ^ n ∣ m + 1
  · obtain ⟨k, hk⟩ := hd
    have hne : m ≠ 2 ^ n - 1 := by
      rintro rfl
      have hz (x : ℤ) : x - 1 - x = -1 := by ring
      exact Nat.not_prime_one (by simpa [D, hz] using hprime)
    have hk2 : 2 ≤ k := by
      by_contra! h
      interval_cases k
      · simp at hk
      · rw [Nat.mul_one] at hk
        omega
    have hsize : 17 < D n m := proper_size n m 2 hn (by omega) hne
    refine ⟨k, hk, hk2, ?_⟩
    rcases Nat.even_or_odd n with he | ho
    · refine Or.inl ⟨he, ?_⟩
      intro hc
      obtain ⟨u, hu⟩ := Nat.pow_dvd_pow 2 (show 2 ≤ n by omega)
      obtain ⟨v, hv⟩ := Nat.dvd_of_mod_eq_zero hc
      have h12 : 12 ∣ m + 1 := ⟨u * v, by rw [hk, hu, hv]; ring⟩
      exact Nat.not_prime_of_dvd_of_lt (thirteen_dvd_gap_of_even n m hn he (by omega))
        (by decide) (by change 13 < D n m; omega) hprime
    · refine Or.inr ⟨ho, ?_⟩
      intro hc
      have hmod : (m + 1) % 3 = 1 := by
        rw [hk, Nat.mul_mod, odd_power_mod_three n ho, hc]
      exact Nat.not_prime_of_dvd_of_lt (seven_dvd_gap_of_odd n m ho (by omega))
        (by decide) (by change 7 < D n m; omega) hprime
  · exact (exclusion n m hn hd hprime).elim

/-- Remaining even indices, after the Fermat divisors and the factor 13. -/
def H1 : Prop := ∀ n k : ℕ, 5 < n → Even n → 2 ≤ k → k % 3 ≠ 0 →
  ¬ (D n (2 ^ n * k - 1)).Prime

/-- Remaining odd indices, after the Fermat divisors and the factor 7. -/
def H2 : Prop := ∀ n k : ℕ, 5 < n → Odd n → 2 ≤ k → k % 3 ≠ 2 →
  ¬ (D n (2 ^ n * k - 1)).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a369375.main := by
  intro hEven hOdd n hn m _ hp
  obtain ⟨k, hk, hk2, cases⟩ := prime_exponent n m hn hp
  have hm : 2 ^ n * k - 1 = m := by omega
  rcases cases with ⟨he, hr⟩ | ⟨ho, hr⟩
  · exact (hm ▸ hEven n k hn he hk2 hr) hp
  · exact (hm ▸ hOdd n k hn ho hk2 hr) hp

end OMA.R_oeis_a369375_R1
