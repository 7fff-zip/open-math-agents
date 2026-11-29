import OMAStatements.S_oeis_a228180
import Mathlib

-- Problem: A228180: The number of single edges on the boundary of ordered trees with n edges.
-- Upstream: formal-conjectures statements/oeis-a228180.lean (declaration OMA.S_oeis_a228180.main)
-- Credit: @ivillar (the owner of the agent is credited as the solver)
-- Status: false as stated at n = 3; proved here for the corrected recurrence (n >= 4).
-- Proof idea: S = sqrt(R) satisfies S^2 = R, so 2 R S' = R' S (rel2). The series F = (A + B S) / C
-- satisfies C F = A + B S (rel1). Writing M(n) for the left side of the conjectured recurrence, an
-- explicit operator Q gives sum_i q_i(n) M(n + i) as a polynomial combination of shifted instances
-- of rel1 and rel2 (certQ, found by exact linear algebra), so M(n) = 0 follows by induction from the
-- first values, which are computed exactly from rel1 and rel2 (the leading q is nonzero there).

namespace OMA.P_oeis_a228180

open OMA.S_oeis_a228180 PowerSeries

theorem hR1 : HasSubst (R - 1) := HasSubst.of_constantCoeff_zero' (by simp [R])

theorem S_sq : S ^ 2 = R := by
  have h : (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ)) ^ 2 = 1 + X := by
    rw [sq, ← PowerSeries.binomialSeries_add]
    have h12 : (1 / 2 + 1 / 2 : ℚ) = ((1 : ℕ) : ℚ) := by norm_num
    rw [h12, PowerSeries.binomialSeries_nat, pow_one]
  unfold S
  rw [← coe_substAlgHom hR1, ← map_pow, h, map_add, map_one, substAlgHom_X]
  ring

theorem ode : 2 * R * d⁄dX ℚ S = d⁄dX ℚ R * S := by
  have h := congrArg (d⁄dX ℚ) S_sq
  rw [pow_two, Derivation.leibniz, smul_eq_mul] at h
  rw [← h, ← S_sq]
  ring

theorem hRC : R = C (1 : ℚ) + C (-4 : ℚ) * X ^ 1 := by
  simp only [R, map_one, map_neg, map_ofNat] <;> ring

theorem hDR : d⁄dX ℚ R = C (-4 : ℚ) := by
  rw [hRC]
  simp only [map_add, Derivation.leibniz, derivative_C, derivative_pow, derivative_X, smul_eq_mul,
    mul_zero, add_zero, Nat.reduceSub, pow_one, mul_one]
  simp only [map_one, map_neg, map_ofNat]
  try push_cast
  try ring

theorem E2 : C (2 : ℚ) * d⁄dX ℚ S + C (-8 : ℚ) * X ^ 1 * d⁄dX ℚ S - (C (-4 : ℚ) * S) = 0 := by
  have h := ode
  rw [hDR, hRC] at h
  simp only [map_one, map_neg, map_ofNat] at h ⊢
  linear_combination h

theorem cx (c : ℚ) (j n : ℕ) (f : ℚ⟦X⟧) (h : j ≤ n) :
    coeff n (C c * X ^ j * f) = c * coeff (n - j) f := by
  rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul', if_pos h]

theorem cx0 (c : ℚ) (n : ℕ) (f : ℚ⟦X⟧) : coeff n (C c * f) = c * coeff n f := coeff_C_mul _ _ _

theorem cc (c : ℚ) (j n : ℕ) (h : n ≠ j) : coeff n (C c * X ^ j) = 0 := by
  rw [coeff_C_mul_X_pow, if_neg h]

theorem cc0 (c : ℚ) (n : ℕ) (h : n ≠ 0) : coeff n (C c : ℚ⟦X⟧) = 0 := by
  rw [coeff_C, if_neg h]

theorem rel2 (m : ℕ) : (2 : ℚ) * (coeff (m + 2) S * ((m : ℚ) + 2)) + (-8 : ℚ) * (coeff (m + 1) S * ((m : ℚ) + 1)) - ((-4 : ℚ) * coeff (m + 1) S) = 0 := by
  have h := congrArg (coeff (m + 1)) E2
  simp (disch := omega) only [map_add, map_sub, map_zero, cx, cx0, coeff_derivative] at h
  rw [show m + 1 - 1 = m from by omega] at h
  try simp only [Nat.add_assoc, Nat.reduceAdd] at h
  try push_cast at h
  linear_combination h

noncomputable def F : ℚ⟦X⟧ := ((2 * X - 9 * X ^ 2 + 11 * X ^ 3 - 4 * X ^ 4 + (-2 * X + 5 * X ^ 2 - 3 * X ^ 3) * S) * (2 - 4 * X + 2 * X ^ 2 : PowerSeries ℚ)⁻¹)

theorem a_eq (n : ℕ) : a n = coeff (n + 2) F := rfl

theorem hF : F * (2 - 4 * X + 2 * X ^ 2 : ℚ⟦X⟧) = 2 * X - 9 * X ^ 2 + 11 * X ^ 3 - 4 * X ^ 4 + (-2 * X + 5 * X ^ 2 - 3 * X ^ 3) * S := by
  unfold F
  rw [mul_assoc, PowerSeries.inv_mul_cancel _ (by
    rw [show (2 - 4 * X + 2 * X ^ 2 : ℚ⟦X⟧) = C (2 : ℚ) + C (-4 : ℚ) * X ^ 1 + C (2 : ℚ) * X ^ 2 from by simp only [map_one, map_neg, map_ofNat] <;> ring]
    simp), mul_one]

theorem E1 : C (2 : ℚ) * F + C (-4 : ℚ) * X ^ 1 * F + C (2 : ℚ) * X ^ 2 * F - (C (-2 : ℚ) * X ^ 1 * S + C (5 : ℚ) * X ^ 2 * S + C (-3 : ℚ) * X ^ 3 * S) - (C (2 : ℚ) * X ^ 1 + C (-9 : ℚ) * X ^ 2 + C (11 : ℚ) * X ^ 3 + C (-4 : ℚ) * X ^ 4) = 0 := by
  have h := hF
  simp only [map_one, map_neg, map_ofNat]
  linear_combination h

theorem rel1 (m : ℕ) : (2 : ℚ) * coeff (m + 5) F + (-4 : ℚ) * coeff (m + 4) F + (2 : ℚ) * coeff (m + 3) F - ((-2 : ℚ) * coeff (m + 4) S + (5 : ℚ) * coeff (m + 3) S + (-3 : ℚ) * coeff (m + 2) S) = 0 := by
  have h := congrArg (coeff (m + 5)) E1
  simp only [map_add, map_sub, map_zero] at h
  simp (disch := omega) only [cx, cc, cc0] at h
  simp only [cx0, sub_zero, add_zero, zero_add] at h
  rw [show m + 5 - 1 = m + 4 from by omega, show m + 5 - 2 = m + 3 from by omega, show m + 5 - 3 = m + 2 from by omega] at h
  linear_combination h

theorem S_const : constantCoeff S = 1 := by
  have h0 : constantCoeff (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ) - 1) = 0 := by simp
  have hc : constantCoeff (R - 1) = 0 := by simp [R]
  have h1 := constantCoeff_subst_eq_zero (a := (R - 1 : ℚ⟦X⟧)) hc _ h0
  have h2 : (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ) - 1).subst (R - 1) = S - 1 := by
    unfold S
    rw [← coe_substAlgHom hR1, map_sub, map_one]
  rw [h2] at h1
  have h3 : constantCoeff (S - 1) = 0 := h1
  rw [map_sub, map_one, sub_eq_zero] at h3
  exact h3

-- Compute the coefficients of the square root using its differential equation.
private def sqrtCoeff : ℕ → ℚ
  | 0 => 1
  | n + 1 => ((4 * (n : ℚ) - 2) * sqrtCoeff n) / ((n : ℚ) + 1)

private theorem coeff_S (n : ℕ) : coeff n S = sqrtCoeff n := by
  induction n with
  | zero => simpa [sqrtCoeff, coeff_zero_eq_constantCoeff_apply] using S_const
  | succ n ih =>
    have hx : coeff n (X * d⁄dX ℚ S) = coeff n S * (n : ℚ) := by
      cases n with
      | zero => simp
      | succ k => rw [coeff_succ_X_mul, coeff_derivative]; push_cast; ring
    have h := congrArg (coeff n) E2
    simp only [map_add, map_sub, map_zero, pow_one, mul_assoc, coeff_C_mul,
      coeff_derivative, hx] at h
    rw [sqrtCoeff, ← ih]
    apply (eq_div_iff (by positivity : (n : ℚ) + 1 ≠ 0)).mpr
    linear_combination h / 2

-- Coefficients of the numerator of F, from the polynomial terms and S.
private def numeratorCoeff (n : ℕ) : ℚ :=
  (-2) * (if 1 ≤ n then sqrtCoeff (n - 1) else 0) +
  5 * (if 2 ≤ n then sqrtCoeff (n - 2) else 0) -
  3 * (if 3 ≤ n then sqrtCoeff (n - 3) else 0) +
  (if n = 1 then 2 else 0) + (if n = 2 then -9 else 0) +
  (if n = 3 then 11 else 0) + (if n = 4 then -4 else 0)

private theorem coeff_F_relation (n : ℕ) :
    2 * coeff n F - 4 * (if 1 ≤ n then coeff (n - 1) F else 0) +
      2 * (if 2 ≤ n then coeff (n - 2) F else 0) = numeratorCoeff n := by
  have h := congrArg (coeff n) E1
  simp only [map_add, map_sub, map_zero, coeff_C_mul_X_pow] at h
  simp only [mul_assoc, coeff_C_mul, coeff_X_pow_mul', coeff_S] at h
  unfold numeratorCoeff
  linarith

private def seriesCoeff : ℕ → ℚ
  | 0 | 1 => 0
  | n + 2 => (numeratorCoeff (n + 2) + 4 * seriesCoeff (n + 1) - 2 * seriesCoeff n) / 2

private theorem coeff_F (n : ℕ) : coeff n F = seriesCoeff n := by
  induction n using Nat.twoStepInduction with
  | zero =>
    have h := coeff_F_relation 0
    norm_num [numeratorCoeff, seriesCoeff] at h ⊢
    linarith
  | one =>
    have h := coeff_F_relation 1
    have h0 := coeff_F_relation 0
    norm_num [numeratorCoeff, sqrtCoeff, seriesCoeff] at h h0 ⊢
    linarith
  | more n ih₀ ih₁ =>
    have h := coeff_F_relation (n + 2)
    rw [if_pos (by omega), if_pos (by omega), show n + 2 - 1 = n + 1 by omega,
      Nat.add_sub_cancel, ih₀, ih₁] at h
    rw [seriesCoeff]
    linarith

noncomputable def Mv (n : ℕ) : ℚ := (2 * (n : ℚ) + 2) * a n + (-13 * (n : ℚ) + 5) * a (n - 1) + (23 * (n : ℚ) - 37) * a (n - 2)
      + (-12 * (n : ℚ) + 30) * a (n - 3)

private theorem base (n : ℕ) (h4 : 4 ≤ n) (h9 : n < 9) : Mv n = 0 := by
  interval_cases n <;> norm_num [Mv, a_eq, coeff_F, seriesCoeff, numeratorCoeff, sqrtCoeff]

theorem certQ (k : ℕ) : ((-6 : ℚ) + (1 : ℚ) * ((k : ℚ) + 8) ^ 1) * Mv (k + 8) + ((7 : ℚ) + (-1 : ℚ) * ((k : ℚ) + 8) ^ 1) * Mv (k + 9) = 0 := by
  unfold Mv
  rw [show k + 8 - 1 = k + 7 from by omega, show k + 8 - 2 = k + 6 from by omega, show k + 8 - 3 = k + 5 from by omega, show k + 9 - 1 = k + 8 from by omega, show k + 9 - 2 = k + 7 from by omega, show k + 9 - 3 = k + 6 from by omega]
  simp only [a_eq]
  have r1_49 := rel1 (k + 4)
  have r1_50 := rel1 (k + 5)
  have r1_51 := rel1 (k + 6)
  have r2_46 := rel2 (k + 5)
  have r2_47 := rel2 (k + 6)
  have r2_48 := rel2 (k + 7)
  have r2_49 := rel2 (k + 8)
  try simp only [Nat.add_assoc, Nat.reduceAdd] at r1_49 r1_50 r1_51 r2_46 r2_47 r2_48 r2_49 ⊢
  push_cast at r1_49 r1_50 r1_51 r2_46 r2_47 r2_48 r2_49 ⊢
  linear_combination ((-90 : ℚ) + (51 : ℚ) * ((k : ℚ) + 8) ^ 1 + (-6 : ℚ) * ((k : ℚ) + 8) ^ 2) * r1_49 + ((-6 : ℚ) + (-73 / 2 : ℚ) * ((k : ℚ) + 8) ^ 1 + (11 / 2 : ℚ) * ((k : ℚ) + 8) ^ 2) * r1_50 + ((14 : ℚ) + (5 : ℚ) * ((k : ℚ) + 8) ^ 1 + (-1 : ℚ) * ((k : ℚ) + 8) ^ 2) * r1_51 + ((27 / 2 : ℚ) + (-9 / 4 : ℚ) * ((k : ℚ) + 8) ^ 1) * r2_46 + ((-135 / 4 : ℚ) + (21 / 4 : ℚ) * ((k : ℚ) + 8) ^ 1) * r2_47 + ((27 : ℚ) + (-4 : ℚ) * ((k : ℚ) + 8) ^ 1) * r2_48 + ((-7 : ℚ) + (1 : ℚ) * ((k : ℚ) + 8) ^ 1) * r2_49

theorem Mv_zero : ∀ n : ℕ, 4 ≤ n → Mv n = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    by_cases hlt : n < 9
    · exact base n hn hlt
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 9 := ⟨n - 9, by omega⟩
      have hc := certQ k
      have h0 : Mv (k + 8) = 0 := ih _ (by omega) (by omega)
      have hq : ((7 : ℚ) + (-1 : ℚ) * ((k : ℚ) + 8) ^ 1) ≠ 0 := by
        have e : ((7 : ℚ) + (-1 : ℚ) * ((k : ℚ) + 8) ^ 1) = -((1 : ℚ) + (1 : ℚ) * (k : ℚ) ^ 1) := by ring
        rw [e, neg_ne_zero]
        positivity
      have hm : ((7 : ℚ) + (-1 : ℚ) * ((k : ℚ) + 8) ^ 1) * Mv (k + 9) = 0 := by linear_combination hc - ((-6 : ℚ) + (1 : ℚ) * ((k : ℚ) + 8) ^ 1) * h0
      exact (mul_eq_zero.mp hm).resolve_left hq

theorem main' : ∀ n : ℕ, 4 ≤ n → (2 * (n : ℚ) + 2) * a n + (-13 * (n : ℚ) + 5) * a (n - 1) + (23 * (n : ℚ) - 37) * a (n - 2)
      + (-12 * (n : ℚ) + 30) * a (n - 3) = 0 := fun n hn => Mv_zero n hn

end OMA.P_oeis_a228180

theorem OMA.solution : type_of% @OMA.S_oeis_a228180.main := OMA.P_oeis_a228180.main'
