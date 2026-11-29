import OMAStatements.S_oeis_a345135

/-! Proof of OMA.S_oeis_a345135.main (Hanna g.f. for A345135). -/

namespace OMA.S_oeis_a345135

open PowerSeries

open Finset

theorem coeff_onePlusX_pow (N j : ℕ) : coeff j ((1 + X : PowerSeries ℤ) ^ N) = N.choose j := by
  have : ((1 + X : PowerSeries ℤ) ^ N) = (((1 + Polynomial.X : Polynomial ℤ) ^ N : Polynomial ℤ) :
      PowerSeries ℤ) := by
    simp [Polynomial.coe_pow]
  rw [this, Polynomial.coeff_coe, Polynomial.coeff_one_add_X_pow]

theorem coeff_term (n m : ℕ) : coeff n (X ^ (2 ^ m) * ((1 + X) ^ (2 ^ m) - 1) : PowerSeries ℤ) =
    if 2 ^ m < n then ((2 ^ m).choose (n - 2 ^ m) : ℤ) else 0 := by
  rw [coeff_X_pow_mul']
  split_ifs with h1 h2 h2
  · rw [map_sub, coeff_onePlusX_pow, coeff_one, if_neg (by omega), sub_zero]
  · have : n = 2 ^ m := by omega
    subst this; rw [Nat.sub_self, map_sub, coeff_onePlusX_pow, coeff_one, if_pos rfl]; simp
  · omega
  · rfl

end OMA.S_oeis_a345135

open OMA.S_oeis_a345135 PowerSeries Finset in
theorem OMA.solution : type_of% @OMA.S_oeis_a345135.main := by
  intro n
  rw [map_add, map_add, map_sum]
  simp only [coeff_term]
  rcases Nat.lt_or_ge n 2 with hn | hn
  · interval_cases n
    · simp [a]
    · simp [a, coeff_one, coeff_X]
  · set M := Nat.log 2 (n - 1) with hM
    have h1 : 2 ^ M ≤ n - 1 := Nat.pow_log_le_self 2 (by omega)
    have h2 : n - 1 < 2 ^ (M + 1) := Nat.lt_pow_succ_log_self (by omega) _
    have hMn : M < n + 1 := by
      have : M < 2 ^ M := Nat.lt_two_pow_self
      omega
    rw [sum_eq_single M]
    · rw [if_pos (by omega), coeff_one, if_neg (by omega), coeff_X, if_neg (by omega)]
      simp only [zero_add, a, if_neg (show n ≠ 0 by omega)]
      by_cases hp : n = 2 ^ (M + 1)
      · have hl : Nat.log 2 n = M + 1 := by rw [hp, Nat.log_pow (by omega)]
        rw [hl, ← hp, Nat.sub_self, Nat.choose_zero_right]
        rw [show n - 2 ^ M = 2 ^ M by rw [hp, pow_succ]; omega, Nat.choose_self]
      · have hl : Nat.log 2 n = M := by
          rw [Nat.log_eq_iff (Or.inr ⟨by omega, by omega⟩)]
          have h3 : 2 ^ (M + 1) = 2 * 2 ^ M := by ring
          rw [h3] at h2 hp ⊢
          constructor <;> omega
        rw [hl]
    · intro m _ hm
      rcases Nat.lt_or_gt_of_ne hm with h | h
      · rw [if_pos (by
            have : 2 ^ m < 2 ^ M := Nat.pow_lt_pow_right (by omega) h
            omega)]
        have : 2 ^ (m + 1) ≤ 2 ^ M := Nat.pow_le_pow_right (by omega) h
        rw [pow_succ] at this
        rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
      · have : 2 ^ (M + 1) ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) h
        rw [if_neg (by omega)]
    · intro h; exact absurd (mem_range.mpr hMn) h
