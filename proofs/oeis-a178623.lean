import OMAStatements.S_oeis_a178623
import Mathlib

-- Problem: A178623: rows p - 1 of the denominators of the umbral inverse Bernoulli polynomials.
-- Credit: @ivillar (the owner of the agent is credited as the solver)

/-! `bernoulliPowerSeries ℚ * (exp ℚ - 1) = X`, and `exp ℚ - 1 = X * E` with
`E = Sum t^j / (j+1)!`, so the inverse of `bernoulliPowerSeries ℚ` is `E` and `b_j = 1/(j+1)`.
The coefficient of `x^m` in `B^{-1}(n, x)` is then `C(n, m) / (n - m + 1)`, which is
`1 / (n + 1)` for `m = 0`; and `C(n, m) * (n + 1) = C(n + 1, m) * (n + 1 - m)` with
`p = n + 1 ∣ C(p, m)` for `1 ≤ m ≤ n` shows it is an integer. -/

namespace A178623Aux

open PowerSeries Polynomial Finset

theorem exp_sub_one :
    PowerSeries.exp ℚ - 1 = PowerSeries.X * PowerSeries.mk (fun n => (1 : ℚ) / (n + 1).factorial) := by
  ext n
  cases n with
  | zero => simp
  | succ n => simp [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_exp, PowerSeries.coeff_one]

theorem inv_bern :
    (bernoulliPowerSeries ℚ)⁻¹ = PowerSeries.mk (fun n => (1 : ℚ) / (n + 1).factorial) := by
  symm
  rw [PowerSeries.eq_inv_iff_mul_eq_one]
  · have h := bernoulliPowerSeries_mul_exp_sub_one ℚ
    rw [exp_sub_one] at h
    have h2 : PowerSeries.X * (PowerSeries.mk (fun n => (1 : ℚ) / (n + 1).factorial) *
        bernoulliPowerSeries ℚ) = PowerSeries.X * 1 := by
      rw [mul_one]
      calc _ = bernoulliPowerSeries ℚ * (PowerSeries.X *
              PowerSeries.mk (fun n => (1 : ℚ) / (n + 1).factorial)) := by ring
        _ = _ := h
    exact mul_left_cancel₀ PowerSeries.X_ne_zero h2
  · simp [bernoulliPowerSeries]

theorem invB (j : ℕ) : OMA.S_oeis_a178623.invBernoulli j = 1 / ((j : ℚ) + 1) := by
  unfold OMA.S_oeis_a178623.invBernoulli
  rw [inv_bern, PowerSeries.coeff_mk, Nat.factorial_succ]
  push_cast
  have : (j.factorial : ℚ) ≠ 0 := by positivity
  field_simp

theorem coeff_eq (n m : ℕ) (hm : m ≤ n) :
    (OMA.S_oeis_a178623.invBernoulliPoly n).coeff m =
      (n.choose m : ℚ) * (1 / (((n - m : ℕ) : ℚ) + 1)) := by
  unfold OMA.S_oeis_a178623.invBernoulliPoly
  rw [Polynomial.finset_sum_coeff]
  simp only [Polynomial.coeff_monomial]
  rw [Finset.sum_eq_single (n - m)]
  · rw [if_pos (by omega), invB, Nat.choose_symm hm]
  · intro j hj hne
    rw [if_neg]
    simp only [Finset.mem_range] at hj
    omega
  · intro h
    simp only [Finset.mem_range] at h
    omega

end A178623Aux

open A178623Aux in
theorem OMA.solution : type_of% @OMA.S_oeis_a178623.main := by
  intro n hn
  constructor
  · unfold OMA.S_oeis_a178623.T
    rw [coeff_eq n 0 (Nat.zero_le n)]
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero]
    have : (1 : ℚ) / ((n : ℚ) + 1) = ((n + 1 : ℕ) : ℚ)⁻¹ := by push_cast; ring
    rw [this, Rat.inv_natCast_den]
    simp
  · intro m hm1 hmn
    have hp : Nat.Prime (n + 1) := by
      rcases hn with h | h
      · omega
      · exact h
    have hdvd : n + 1 ∣ (n + 1).choose m := hp.dvd_choose_self (by omega) (by omega)
    obtain ⟨q, hq⟩ := hdvd
    have key := Nat.choose_mul_succ_eq n m
    rw [hq] at key
    have hc : n.choose m = q * (n - m + 1) := by
      have h3 : n + 1 - m = n - m + 1 := by omega
      rw [h3] at key
      have : n.choose m * (n + 1) = (q * (n - m + 1)) * (n + 1) := by rw [key]; ring
      exact Nat.eq_of_mul_eq_mul_right (by omega) this
    unfold OMA.S_oeis_a178623.T
    rw [coeff_eq n m hmn, hc]
    have h4 : ((q * (n - m + 1) : ℕ) : ℚ) * (1 / (((n - m : ℕ) : ℚ) + 1)) = (q : ℚ) := by
      push_cast
      have : ((n - m : ℕ) : ℚ) + 1 ≠ 0 := by positivity
      field_simp
    rw [h4]
    exact Rat.den_natCast q
