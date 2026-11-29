import OMAStatements.S_oeis_a026027
import Mathlib

-- Problem: A026027: a(n) = number of (s(0), s(1), ..., s(2*n-1)) such that s(i) is a nonnegative integer and |s(i) - s(i-1)| = 1 for i = 1,2,...,n, s(0) = 3, s(2*n-1) = 6. Also a(n) = T(2*n-1,n-2), where T is defined in A026022.
-- Upstream: formal-conjectures statements/oeis-a026027.lean (declaration OMA.S_oeis_a026027.main)
-- Credit: @ivillar (the owner of the agent is credited as the solver)
-- Status: proved here (the conjectured recurrence holds for the series as defined).
-- Proof idea: S = sqrt(R) satisfies S^2 = R, so 2 R S' = R' S (rel2). The series F = (A + B S) / C
-- satisfies C F = A + B S (rel1). Writing M(n) for the left side of the conjectured recurrence, an
-- exact linear combination of shifted instances of rel1 and rel2 gives a nonzero multiple
-- of M(n) for n ≥ 7. The two smaller indices follow by evaluating the square-root coefficients.

namespace OMA.P_oeis_a026027

open OMA.S_oeis_a026027 PowerSeries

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
  simp only [R, map_one, map_neg, map_ofNat]
  ring

theorem hDR : d⁄dX ℚ R = C (-4 : ℚ) := by
  rw [hRC]
  simp only [map_add, Derivation.leibniz, derivative_C, derivative_pow, derivative_X, smul_eq_mul,
    mul_zero, add_zero, Nat.reduceSub, pow_one, mul_one]
  simp only [map_one, map_neg, map_ofNat]
  push_cast
  ring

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

noncomputable def F : ℚ⟦X⟧ := ((X ^ 5 - 9 * X ^ 6 + 28 * X ^ 7 - 35 * X ^ 8 + 14 * X ^ 9 + (-X ^ 5 + 7 * X ^ 6 - 16 * X ^ 7 + 13 * X ^ 8 - 2 * X ^ 9) * S) * (2 : PowerSeries ℚ)⁻¹)

theorem a_eq (n : ℕ) : a n = coeff (n + 10) F := rfl

theorem hF : F * (2 : ℚ⟦X⟧) = X ^ 5 - 9 * X ^ 6 + 28 * X ^ 7 - 35 * X ^ 8 + 14 * X ^ 9 + (-X ^ 5 + 7 * X ^ 6 - 16 * X ^ 7 + 13 * X ^ 8 - 2 * X ^ 9) * S := by
  unfold F
  rw [mul_assoc, PowerSeries.inv_mul_cancel _ (by
    rw [show (2 : ℚ⟦X⟧) = C (2 : ℚ) from by simp only [map_one, map_neg, map_ofNat] <;> ring]
    simp), mul_one]

theorem E1 : C (2 : ℚ) * F - (C (-1 : ℚ) * X ^ 5 * S + C (7 : ℚ) * X ^ 6 * S + C (-16 : ℚ) * X ^ 7 * S + C (13 : ℚ) * X ^ 8 * S + C (-2 : ℚ) * X ^ 9 * S) - (C (1 : ℚ) * X ^ 5 + C (-9 : ℚ) * X ^ 6 + C (28 : ℚ) * X ^ 7 + C (-35 : ℚ) * X ^ 8 + C (14 : ℚ) * X ^ 9) = 0 := by
  have h := hF
  simp only [map_one, map_neg, map_ofNat]
  linear_combination h

theorem rel1 (m : ℕ) : (2 : ℚ) * coeff (m + 10) F - ((-1 : ℚ) * coeff (m + 5) S + (7 : ℚ) * coeff (m + 4) S + (-16 : ℚ) * coeff (m + 3) S + (13 : ℚ) * coeff (m + 2) S + (-2 : ℚ) * coeff (m + 1) S) = 0 := by
  have h := congrArg (coeff (m + 10)) E1
  simp only [map_add, map_sub, map_zero] at h
  simp (disch := omega) only [cx, cc, cc0] at h
  simp only [cx0, sub_zero, add_zero, zero_add] at h
  rw [show m + 10 - 5 = m + 5 from by omega, show m + 10 - 6 = m + 4 from by omega, show m + 10 - 7 = m + 3 from by omega, show m + 10 - 8 = m + 2 from by omega, show m + 10 - 9 = m + 1 from by omega] at h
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

private theorem a_coeff_formula (n : ℕ) :
    a n = (-sqrtCoeff (n + 5) + 7 * sqrtCoeff (n + 4) - 16 * sqrtCoeff (n + 3) +
      13 * sqrtCoeff (n + 2) - 2 * sqrtCoeff (n + 1)) / 2 := by
  have h := rel1 n
  simp only [← a_eq, coeff_S] at h
  linarith

noncomputable def Mv (n : ℕ) : ℚ := (13 * (n : ℚ) ^ 2 + 183 * (n : ℚ) + 590) * a n
      + (13 * (n : ℚ) ^ 2 - 969 * (n : ℚ) - 3490) * a (n - 1)
      + (-406 * (n : ℚ) ^ 2 + 2160 * (n : ℚ) + 1516) * a (n - 2)
      + (584 * (n : ℚ) ^ 2 - 2916 * (n : ℚ) + 3640) * a (n - 3)

theorem base5 : Mv 5 = 0 := by
  norm_num [Mv, a_coeff_formula, sqrtCoeff]

theorem base6 : Mv 6 = 0 := by
  norm_num [Mv, a_coeff_formula, sqrtCoeff]

theorem certQ (k : ℕ) : (-4 / 13 : ℚ) * Mv (k + 7) = 0 := by
  unfold Mv
  rw [show k + 7 - 1 = k + 6 by omega, show k + 7 - 2 = k + 5 by omega,
    show k + 7 - 3 = k + 4 by omega]
  simp only [a_eq]
  have r1_49 := rel1 (k + 4)
  have r1_50 := rel1 (k + 5)
  have r1_51 := rel1 (k + 6)
  have r1_52 := rel1 (k + 7)
  have r2_40 := rel2 (k + 4)
  have r2_41 := rel2 (k + 5)
  have r2_42 := rel2 (k + 6)
  have r2_43 := rel2 (k + 7)
  have r2_44 := rel2 (k + 8)
  have r2_45 := rel2 (k + 9)
  have r2_46 := rel2 (k + 10)
  try simp only [Nat.add_assoc, Nat.reduceAdd] at r1_49 r1_50 r1_51 r1_52 r2_40 r2_41 r2_42 r2_43 r2_44 r2_45 r2_46 ⊢
  push_cast at r1_49 r1_50 r1_51 r1_52 r2_40 r2_41 r2_42 r2_43 r2_44 r2_45 r2_46 ⊢
  linear_combination ((-288 / 13 : ℚ) + (1160 / 13 : ℚ) * ((k : ℚ) + 5) ^ 1 + (-1168 / 13 : ℚ) * ((k : ℚ) + 5) ^ 2) * r1_49 + ((-648 : ℚ) + (-1072 / 13 : ℚ) * ((k : ℚ) + 5) ^ 1 + (812 / 13 : ℚ) * ((k : ℚ) + 5) ^ 2) * r1_50 + ((10752 / 13 : ℚ) + (1834 / 13 : ℚ) * ((k : ℚ) + 5) ^ 1 + (-2 : ℚ) * ((k : ℚ) + 5) ^ 2) * r1_51 + ((-2016 / 13 : ℚ) + (-470 / 13 : ℚ) * ((k : ℚ) + 5) ^ 1 + (-2 : ℚ) * ((k : ℚ) + 5) ^ 2) * r1_52 + ((144 / 13 : ℚ) + (-292 / 13 : ℚ) * ((k : ℚ) + 5) ^ 1) * r2_40 + ((-3204 / 13 : ℚ) + (156 : ℚ) * ((k : ℚ) + 5) ^ 1) * r2_41 + ((9466 / 13 : ℚ) + (-3155 / 13 : ℚ) * ((k : ℚ) + 5) ^ 1) * r2_42 + ((-10989 / 13 : ℚ) + (1893 / 13 : ℚ) * ((k : ℚ) + 5) ^ 1) * r2_43 + ((6036 / 13 : ℚ) + (-393 / 13 : ℚ) * ((k : ℚ) + 5) ^ 1) * r2_44 + ((-1544 / 13 : ℚ) + (-2 : ℚ) * ((k : ℚ) + 5) ^ 1) * r2_45 + ((144 / 13 : ℚ) + (1 : ℚ) * ((k : ℚ) + 5) ^ 1) * r2_46

theorem Mv_zero (n : ℕ) (hn : 5 ≤ n) : Mv n = 0 := by
  by_cases hlt : n < 7
  · interval_cases n
    · exact base5
    · exact base6
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 7 := ⟨n - 7, by omega⟩
    exact (mul_eq_zero.mp (certQ k)).resolve_left (by norm_num)

theorem main' : ∀ n : ℕ, 5 ≤ n → (13 * (n : ℚ) ^ 2 + 183 * (n : ℚ) + 590) * a n
      + (13 * (n : ℚ) ^ 2 - 969 * (n : ℚ) - 3490) * a (n - 1)
      + (-406 * (n : ℚ) ^ 2 + 2160 * (n : ℚ) + 1516) * a (n - 2)
      + (584 * (n : ℚ) ^ 2 - 2916 * (n : ℚ) + 3640) * a (n - 3) = 0 := fun n hn => Mv_zero n hn

end OMA.P_oeis_a026027

theorem OMA.solution : type_of% @OMA.S_oeis_a026027.main := OMA.P_oeis_a026027.main'
