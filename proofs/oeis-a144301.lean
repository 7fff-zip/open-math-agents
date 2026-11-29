import OMAStatements.S_oeis_a144301

namespace A144301Proof

/- The shifted sequence is a binomial sum of the odd double factorials.
   We obtain its generating function by substituting X/(1-X)^2 in the
   auxiliary series, contract their recurrence in pairs, and construct
   the Q tails from the resulting denominators. -/

open PowerSeries OMA.S_oeis_a144301
open scoped BigOperators

/-- Coefficients of the auxiliary series before substitution.
The rising-factorial calculation is adapted from Math Hub's A001498 proof. -/
private def weight (k m : ℕ) : ℚ :=
  (k.ascFactorial (2 * m) : ℚ) / ((2 : ℚ) ^ m * (m.factorial : ℚ))

private theorem weight_zero (k : ℕ) : weight k 0 = 1 := by
  simp [weight]

private theorem weight_zero_succ (m : ℕ) : weight 0 (m + 1) = 0 := by
  simp [weight, show 2 * (m + 1) = (2 * m + 1) + 1 by omega, Nat.zero_ascFactorial]

private theorem peel_asc (k m : ℕ) :
    k.ascFactorial (m + 1) = k * (k + 1).ascFactorial m := by
  rw [Nat.ascFactorial_succ, ← Nat.succ_ascFactorial]

private theorem weight_step (k m : ℕ) :
    weight (k + 1) (m + 1) - weight k (m + 1) = ((k + 1 : ℕ) : ℚ) * weight (k + 2) m := by
  have hlen : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
  have ha : (k + 1).ascFactorial (2 * (m + 1)) =
      ((k + 1) + (2 * m + 1)) * ((k + 1) * (k + 2).ascFactorial (2 * m)) := by
    rw [hlen, Nat.ascFactorial_succ, peel_asc (k + 1) (2 * m)]
  have hb : k.ascFactorial (2 * (m + 1)) =
      k * ((k + 1) * (k + 2).ascFactorial (2 * m)) := by
    rw [hlen, peel_asc k (2 * m + 1), peel_asc (k + 1) (2 * m)]
  unfold weight
  rw [ha, hb, pow_succ, Nat.factorial_succ]
  push_cast
  have hm : (m.factorial : ℚ) ≠ 0 := by positivity
  have hm' : (m : ℚ) + 1 ≠ 0 := by positivity
  field_simp
  ring

private theorem weight_one_step (m : ℕ) : weight 1 (m + 1) = (2 * (m : ℚ) + 1) * weight 1 m := by
  unfold weight
  rw [Nat.one_ascFactorial, Nat.one_ascFactorial,
    show 2 * (m + 1) = (2 * m + 1) + 1 by omega, Nat.factorial_succ (2 * m + 1),
    Nat.factorial_succ (2 * m), Nat.factorial_succ m, pow_succ]
  push_cast
  have hm : (m.factorial : ℚ) ≠ 0 := by positivity
  have hm' : (m : ℚ) + 1 ≠ 0 := by positivity
  field_simp
  ring

private def besselTerm (n j : ℕ) : ℚ :=
  weight 1 j * ((n + j).choose (2 * j) : ℚ)

private theorem besselTerm_zero (n : ℕ) : besselTerm n 0 = 1 := by
  simp [besselTerm, weight_zero]

private theorem besselTerm_above {n j : ℕ} (h : n < j) : besselTerm n j = 0 := by
  simp [besselTerm, Nat.choose_eq_zero_of_lt (show n + j < 2 * j by omega)]

private theorem besselTerm_step (n j : ℕ) :
    besselTerm (n + 2) (j + 1) - besselTerm n (j + 1) =
      (2 * (n : ℚ) + 3) * besselTerm (n + 1) j := by
  let M := n + j + 1
  let K := 2 * j
  have pascal (p q : ℕ) : ((p + 1).choose (q + 1) : ℚ) =
      (p.choose q : ℚ) + (p.choose (q + 1) : ℚ) := by
    rw [Nat.choose_succ_succ', Nat.cast_add]
  have adjacent : ((M : ℚ) + 1) * (M.choose K : ℚ) =
      ((M + 1).choose (K + 1) : ℚ) * ((K : ℚ) + 1) := by
    exact_mod_cast Nat.add_one_mul_choose_eq M K
  have diff : ((K : ℚ) + 1) * (((M + 2).choose (K + 2) : ℚ) -
      (M.choose (K + 2) : ℚ)) =
      (2 * (M : ℚ) + 1 - (K : ℚ)) * (M.choose K : ℚ) := by
    rw [show M + 2 = M + 1 + 1 by omega, show K + 2 = K + 1 + 1 by omega,
      pascal (M + 1) (K + 1), pascal M (K + 1)]
    rw [pascal M K] at adjacent ⊢
    linear_combination -2 * adjacent
  unfold besselTerm
  rw [weight_one_step, show n + 2 + (j + 1) = M + 2 by omega,
    show n + (j + 1) = M by omega, show 2 * (j + 1) = K + 2 by omega,
    show n + 1 + j = M by omega]
  dsimp [M, K] at diff
  push_cast at diff
  linear_combination weight 1 j * diff

private def bessel (n : ℕ) : ℚ :=
  ∑ j ∈ Finset.range (n + 1), besselTerm n j

private theorem bessel_step (n : ℕ) :
    bessel (n + 2) = (2 * (n : ℚ) + 3) * bessel (n + 1) + bessel n := by
  have hpad : (∑ j ∈ Finset.range (n + 3), besselTerm n j) = bessel n := by
    rw [show n + 3 = n + 2 + 1 by omega, Finset.sum_range_succ,
      show n + 2 = n + 1 + 1 by omega, Finset.sum_range_succ]
    simp [bessel, besselTerm_above (show n < n + 1 by omega),
      besselTerm_above (show n < n + 1 + 1 by omega)]
  apply eq_add_of_sub_eq
  calc
    bessel (n + 2) - bessel n =
        ∑ j ∈ Finset.range (n + 3), (besselTerm (n + 2) j - besselTerm n j) := by
      rw [Finset.sum_sub_distrib, hpad]
      rfl
    _ = (2 * (n : ℚ) + 3) * bessel (n + 1) := by
      rw [show n + 3 = n + 2 + 1 by omega, Finset.sum_range_succ']
      simp only [besselTerm_zero, sub_self, add_zero]
      unfold bessel
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => besselTerm_step n j

private theorem a_succ_eq_bessel (n : ℕ) : (a (n + 1) : ℚ) = bessel n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [a, bessel, besselTerm_zero]
  | one =>
    have h : weight 1 1 = 1 := by simpa [weight_zero] using weight_one_step 0
    norm_num [a, bessel, Finset.sum_range_succ, besselTerm, weight_zero, h]
  | more n hn hn' =>
    rw [show n + 2 + 1 = (n + 1) + 2 by omega, a, bessel_step]
    push_cast
    rw [hn', hn]
    ring

private def F (k : ℕ) : PowerSeries ℚ := mk (weight k)

private theorem F_zero : F 0 = 1 := by
  apply PowerSeries.ext
  intro n
  cases n with
  | zero => simp [F, weight_zero]
  | succ n => simp [F, weight_zero_succ]

private theorem F_step (k : ℕ) :
    F (k + 1) - F k = X * (C ((k : ℚ) + 1) * F (k + 2)) := by
  apply PowerSeries.ext
  intro n
  cases n with
  | zero => simp [coeff_zero_eq_constantCoeff_apply, F, weight_zero]
  | succ n =>
    simp only [F, map_sub, coeff_succ_X_mul, coeff_C_mul, coeff_mk]
    simpa only [Nat.cast_add, Nat.cast_one] using weight_step k n

private noncomputable def v : PowerSeries ℚ := X * (invOneSubPow ℚ 2).val

private theorem v_subst : HasSubst v :=
  HasSubst.of_constantCoeff_zero' (by simp [v])

private noncomputable def substV : PowerSeries ℚ →ₐ[ℚ] PowerSeries ℚ :=
  substAlgHom v_subst

private noncomputable def B (k : ℕ) : PowerSeries ℚ := substV (F k)

private theorem B_zero : B 0 = 1 := by simp [B, F_zero]

private theorem substV_X : substV X = v := substAlgHom_X v_subst

private theorem B_step (k : ℕ) :
    B (k + 1) - B k = v * (C ((k : ℚ) + 1) * B (k + 2)) := by
  have h := congrArg substV (F_step k)
  simp only [map_sub, map_mul] at h
  rw [substV_X, ← algebraMap_eq, AlgHom.commutes, algebraMap_eq] at h
  exact h

private theorem inv_square_pow (m : ℕ) :
    (invOneSubPow ℚ 2).val ^ m = (invOneSubPow ℚ (2 * m)).val := by
  induction m with
  | zero => simp [invOneSubPow_zero]
  | succ m ih =>
    rw [pow_succ, ih, Nat.mul_succ, invOneSubPow_add]
    rfl

private theorem substV_trunc (k n : ℕ) :
    substV (↑((F k).trunc n)) = ∑ j ∈ Finset.range n, C (weight k j) * v ^ j := by
  rw [substV, substAlgHom_coe, trunc_apply, Nat.Ico_zero_eq_range]
  simp [F, Polynomial.aeval_monomial, algebraMap_eq]

private theorem B_split (k n : ℕ) :
    B k = v ^ n * substV (mk fun i => coeff (i + n) (F k)) +
      ∑ j ∈ Finset.range n, C (weight k j) * v ^ j := by
  have h := congrArg substV ((F k).eq_X_pow_mul_shift_add_trunc n)
  simpa only [B, map_add, map_mul, map_pow, substV_X, substV_trunc] using h

private theorem B_const (k : ℕ) : constantCoeff (B k) = 1 := by
  rw [B_split k 1]
  simp [v, weight_zero]

private theorem coeff_B_one (n : ℕ) :
    coeff n ((invOneSubPow ℚ 1).val * B 1) = bessel n := by
  have hp (j : ℕ) : (invOneSubPow ℚ 1).val * v ^ j =
      X ^ j * (invOneSubPow ℚ (2 * j + 1)).val := by
    rw [v, mul_pow, inv_square_pow, invOneSubPow_add, Units.val_mul]
    ring
  rw [B_split 1 (n + 1), mul_add, map_add]
  have hr (p : PowerSeries ℚ) :
      coeff n ((invOneSubPow ℚ 1).val * (v ^ (n + 1) * p)) = 0 := by
    rw [← mul_assoc, hp, mul_assoc, coeff_X_pow_mul', if_neg (by omega)]
  rw [hr, zero_add, Finset.mul_sum, map_sum]
  unfold bessel
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjn : j ≤ n := by simpa using hj
  rw [show (invOneSubPow ℚ 1).val * (C (weight 1 j) * v ^ j) =
    C (weight 1 j) * ((invOneSubPow ℚ 1).val * v ^ j) by ring,
    hp, coeff_C_mul, coeff_X_pow_mul', if_pos hjn,
    invOneSubPow_val_succ_eq_mk_add_choose, coeff_mk, besselTerm,
    show 2 * j + (n - j) = n + j by omega]

private theorem gf_eq :
    gf - 1 = X * ((invOneSubPow ℚ 1).val * B 1) := by
  apply PowerSeries.ext
  intro n
  cases n with
  | zero => simp [gf, a]
  | succ n =>
    rw [coeff_succ_X_mul, coeff_B_one]
    simpa [gf, coeff_one] using a_succ_eq_bessel n

private theorem B_step_cast (k : ℕ) :
    B (k + 1) - B k = v * ((k : PowerSeries ℚ) + 1) * B (k + 2) := by
  rw [B_step, map_add, map_natCast, map_one, mul_assoc]

/-- Contract the auxiliary recurrence in pairs, starting with B 0 = 1. -/
private noncomputable def R : ℕ → PowerSeries ℚ
  | 0 => 1
  | k + 1 => B (2 * k + 1)

private theorem R_const (k : ℕ) : constantCoeff (R k) = 1 := by
  cases k <;> simp [R, B_const]

private theorem R_step (k : ℕ) :
    R k = (1 - (4 * (k : PowerSeries ℚ) + 1) * v) * R (k + 1) -
      (2 * ((k : PowerSeries ℚ) + 1) * (2 * (k : PowerSeries ℚ) + 1)) *
        v ^ 2 * R (k + 2) := by
  cases k with
  | zero =>
    simp only [R, Nat.cast_zero, mul_zero, zero_add]
    have h₀ := B_step_cast 0
    have h₁ := B_step_cast 1
    rw [B_zero] at h₀
    push_cast at h₀ h₁
    linear_combination -h₀ - v * h₁
  | succ k =>
    have h₀ := B_step_cast (2 * k + 1)
    have h₁ := B_step_cast (2 * k + 2)
    have h₂ := B_step_cast (2 * k + 3)
    simp only [R]
    have ha : 2 * (k + 1) + 1 = 2 * k + 3 := by omega
    have hb : 2 * (k + 1 + 1) + 1 = 2 * k + 5 := by omega
    rw [ha, hb]
    push_cast at h₀ h₁ h₂ ⊢
    linear_combination -h₀ - h₁ - v * (2 * (k : PowerSeries ℚ) + 3) * h₂

private noncomputable def W : PowerSeries ℚ := (1 - X) ^ 2

private theorem W_const : constantCoeff W = 1 := by simp [W]

private theorem Wv : W * v = X := by
  have h : W * (invOneSubPow ℚ 2).val = 1 := by
    rw [W, ← invOneSubPow_inv_eq_one_sub_pow]
    exact (invOneSubPow ℚ 2).inv_val
  rw [v, mul_left_comm, h, mul_one]

private theorem diagonal_eq (k : ℕ) :
    diagonal k = W - (4 * (k : PowerSeries ℚ) + 1) * X := by
  rw [diagonal, W, map_mul, map_ofNat, map_natCast]
  ring

private theorem numerator_eq (k : ℕ) :
    numerator k = 2 * ((k : PowerSeries ℚ) + 1) * (2 * (k : PowerSeries ℚ) + 1) * X ^ 2 := by
  simp [numerator, map_mul, map_add, map_ofNat]

private theorem R_step_clear (k : ℕ) :
    W ^ 2 * R k = W * diagonal k * R (k + 1) - numerator k * R (k + 2) := by
  calc
    _ = W * (W - (4 * (k : PowerSeries ℚ) + 1) * (W * v)) * R (k + 1) -
        2 * ((k : PowerSeries ℚ) + 1) * (2 * (k : PowerSeries ℚ) + 1) *
          (W * v) ^ 2 * R (k + 2) := by
      linear_combination W ^ 2 * R_step k
    _ = _ := by rw [Wv, diagonal_eq, numerator_eq]

private theorem nonzero_of_const_one {p : PowerSeries ℚ} (hp : constantCoeff p = 1) :
    p ≠ 0 := by
  intro hz
  rw [hz, map_zero] at hp
  exact zero_ne_one hp

/-- The denominators of the contracted fraction. -/
private noncomputable def U (k : ℕ) : PowerSeries ℚ := W * R k * (R (k + 1))⁻¹

private theorem U_mul (k : ℕ) : U k * R (k + 1) = W * R k := by
  rw [U, mul_assoc, PowerSeries.inv_mul_cancel _ (by simp [R_const]), mul_one]

private theorem U_const (k : ℕ) : constantCoeff (U k) = 1 := by
  simp [U, W_const, R_const]

private theorem U_step (k : ℕ) :
    (diagonal k - U k) * U (k + 1) = numerator k := by
  apply mul_right_cancel₀ (nonzero_of_const_one (R_const (k + 2)))
  calc
    _ = (diagonal k - U k) * (U (k + 1) * R (k + 2)) := by ring
    _ = W * diagonal k * R (k + 1) - W * (U k * R (k + 1)) := by
      rw [U_mul (k + 1)]
      ring
    _ = _ := by
      rw [U_mul k]
      linear_combination -R_step_clear k

/-- Gladkovskii's tails are obtained by dividing each diagonal by its denominator. -/
private noncomputable def Q (k : ℕ) : PowerSeries ℚ := diagonal k * (U k)⁻¹

private theorem Q_mul (k : ℕ) : Q k * U k = diagonal k := by
  rw [Q, mul_assoc, PowerSeries.inv_mul_cancel _ (by simp [U_const]), mul_one]

private theorem Q_const (k : ℕ) : constantCoeff (Q k) = 1 := by
  simp [Q, diagonal, U_const]

private theorem Q_step (k : ℕ) :
    (1 - Q k) * (numerator k * Q (k + 1) - diagonal k * diagonal (k + 1)) =
      numerator k * Q (k + 1) := by
  have h : numerator k * Q (k + 1) = (diagonal k - U k) * diagonal (k + 1) := by
    rw [← U_step, mul_assoc, mul_comm (U (k + 1)), Q_mul]
  rw [h]
  linear_combination diagonal (k + 1) * Q_mul k

private theorem Q_gf : diagonal 0 * (gf - 1) = X * (1 - X) * Q 0 := by
  have h : Q 0 * W = diagonal 0 * B 1 := by
    calc
      _ = Q 0 * (U 0 * R 1) := by rw [U_mul, R, mul_one]
      _ = _ := by rw [← mul_assoc, Q_mul, R]
  have hi : (invOneSubPow ℚ 1).val * W = 1 - X := by
    rw [mul_comm, W]
    simpa only [pow_one] using one_sub_pow_add_mul_invOneSubPow_val_eq_one_sub_pow ℚ 1 1
  rw [gf_eq]
  calc
    _ = X * ((invOneSubPow ℚ 1).val * (diagonal 0 * B 1)) := by ring
    _ = _ := by
      rw [← h]
      calc
        _ = X * ((invOneSubPow ℚ 1).val * W) * Q 0 := by ring
        _ = _ := by rw [hi]

end A144301Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a144301.main :=
  ⟨A144301Proof.Q, A144301Proof.Q_const, A144301Proof.Q_step, A144301Proof.Q_gf⟩
