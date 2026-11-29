import OMAStatements.S_oeis_a026571
import Mathlib

-- Problem: A026571: a(n) = T(n,n-2), T given by A026568. Also a(n) = number of integer strings s(0), ..., s(n) counted by T, such that s(n) = 2.
-- Upstream: formal-conjectures statements/oeis-a026571.lean (declaration OMA.S_oeis_a026571.main)
-- Credit: @ivillar (the owner of the agent is credited as the solver)
-- Status: proved here (the conjectured recurrence holds for the series as defined).
-- Proof idea: S = sqrt(R) satisfies S^2 = R, so 2 R S' = R' S (rel2). The series F = (A + B S) / C
-- satisfies C F = A + B S (rel1). Writing M(n) for the left side of the conjectured recurrence, an
-- explicit operator Q gives sum_i q_i(n) M(n + i) as a polynomial combination of shifted instances
-- of rel1 and rel2 (certQ, found by exact linear algebra), so M(n) = 0 follows by induction from the
-- first values, computed from coefficient relations for S² and F.

namespace OMA.P_oeis_a026571

open OMA.S_oeis_a026571 PowerSeries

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

theorem hRC : R = C (1 : ℚ) + C (-2 : ℚ) * X ^ 1 + C (-3 : ℚ) * X ^ 2 + C (4 : ℚ) * X ^ 3 := by
  simp only [R, map_one, map_neg, map_ofNat] <;> ring

theorem hDR : d⁄dX ℚ R = C (-2 : ℚ) + C (-6 : ℚ) * X ^ 1 + C (12 : ℚ) * X ^ 2 := by
  rw [hRC]
  simp only [map_add, Derivation.leibniz, derivative_C, derivative_pow, derivative_X, smul_eq_mul,
    mul_zero, add_zero, Nat.reduceSub, pow_one, mul_one]
  simp only [map_one, map_neg, map_ofNat]
  try push_cast
  try ring

theorem E2 : C (2 : ℚ) * d⁄dX ℚ S + C (-4 : ℚ) * X ^ 1 * d⁄dX ℚ S + C (-6 : ℚ) * X ^ 2 * d⁄dX ℚ S + C (8 : ℚ) * X ^ 3 * d⁄dX ℚ S - (C (-2 : ℚ) * S + C (-6 : ℚ) * X ^ 1 * S + C (12 : ℚ) * X ^ 2 * S) = 0 := by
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

theorem rel2 (m : ℕ) : (2 : ℚ) * (coeff (m + 4) S * ((m : ℚ) + 4)) + (-4 : ℚ) * (coeff (m + 3) S * ((m : ℚ) + 3)) + (-6 : ℚ) * (coeff (m + 2) S * ((m : ℚ) + 2)) + (8 : ℚ) * (coeff (m + 1) S * ((m : ℚ) + 1)) - ((-2 : ℚ) * coeff (m + 3) S + (-6 : ℚ) * coeff (m + 2) S + (12 : ℚ) * coeff (m + 1) S) = 0 := by
  have h := congrArg (coeff (m + 3)) E2
  simp (disch := omega) only [map_add, map_sub, map_zero, cx, cx0, coeff_derivative] at h
  rw [show m + 3 - 1 = m + 2 from by omega, show m + 3 - 2 = m + 1 from by omega, show m + 3 - 3 = m from by omega] at h
  try simp only [Nat.add_assoc, Nat.reduceAdd] at h
  try push_cast at h
  linear_combination h

noncomputable def F : ℚ⟦X⟧ := ((-X ^ 2 + 2 * X ^ 3 + 3 * X ^ 4 - 4 * X ^ 5 + (X ^ 2 - X ^ 3 - 2 * X ^ 4) * S) * (2 - 4 * X - 6 * X ^ 2 + 8 * X ^ 3 : PowerSeries ℚ)⁻¹)

theorem a_eq (n : ℕ) : a n = coeff (n + 4) F := rfl

theorem hF : F * (2 - 4 * X - 6 * X ^ 2 + 8 * X ^ 3 : ℚ⟦X⟧) = -X ^ 2 + 2 * X ^ 3 + 3 * X ^ 4 - 4 * X ^ 5 + (X ^ 2 - X ^ 3 - 2 * X ^ 4) * S := by
  unfold F
  rw [mul_assoc, PowerSeries.inv_mul_cancel _ (by
    rw [show (2 - 4 * X - 6 * X ^ 2 + 8 * X ^ 3 : ℚ⟦X⟧) = C (2 : ℚ) + C (-4 : ℚ) * X ^ 1 + C (-6 : ℚ) * X ^ 2 + C (8 : ℚ) * X ^ 3 from by simp only [map_one, map_neg, map_ofNat] <;> ring]
    simp), mul_one]

theorem E1 : C (2 : ℚ) * F + C (-4 : ℚ) * X ^ 1 * F + C (-6 : ℚ) * X ^ 2 * F + C (8 : ℚ) * X ^ 3 * F - (C (1 : ℚ) * X ^ 2 * S + C (-1 : ℚ) * X ^ 3 * S + C (-2 : ℚ) * X ^ 4 * S) - (C (-1 : ℚ) * X ^ 2 + C (2 : ℚ) * X ^ 3 + C (3 : ℚ) * X ^ 4 + C (-4 : ℚ) * X ^ 5) = 0 := by
  have h := hF
  simp only [map_one, map_neg, map_ofNat]
  linear_combination h

theorem rel1 (m : ℕ) : (2 : ℚ) * coeff (m + 6) F + (-4 : ℚ) * coeff (m + 5) F + (-6 : ℚ) * coeff (m + 4) F + (8 : ℚ) * coeff (m + 3) F - ((1 : ℚ) * coeff (m + 4) S + (-1 : ℚ) * coeff (m + 3) S + (-2 : ℚ) * coeff (m + 2) S) = 0 := by
  have h := congrArg (coeff (m + 6)) E1
  simp only [map_add, map_sub, map_zero] at h
  simp (disch := omega) only [cx, cc, cc0] at h
  simp only [cx0, sub_zero, add_zero, zero_add] at h
  rw [show m + 6 - 1 = m + 5 from by omega, show m + 6 - 2 = m + 4 from by omega, show m + 6 - 3 = m + 3 from by omega, show m + 6 - 4 = m + 2 from by omega] at h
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

private def radicandCoeff (n : ℕ) : ℚ :=
  (if n = 0 then 1 else 0) + (if n = 1 then -2 else 0) +
  (if n = 2 then -3 else 0) + (if n = 3 then 4 else 0)

private theorem coeff_R (n : ℕ) : coeff n R = radicandCoeff n := by
  simp only [hRC, map_add, coeff_C_mul_X_pow, coeff_C, radicandCoeff]

-- Remove the two endpoint terms from the convolution for S * S.
private def sqrtCoeff : ℕ → ℚ
  | 0 => 1
  | n + 1 =>
    (radicandCoeff (n + 1) - ∑ i : Fin n, sqrtCoeff (i.val + 1) * sqrtCoeff (n - i.val)) / 2
termination_by n => n
decreasing_by all_goals have := i.isLt; omega

private theorem coeff_S (m : ℕ) : coeff m S = sqrtCoeff m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    cases m with
    | zero => simpa [sqrtCoeff, coeff_zero_eq_constantCoeff_apply] using S_const
    | succ n =>
      have h := congrArg (coeff (n + 1)) S_sq
      rw [pow_two, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
        Finset.sum_range_succ', Finset.sum_range_succ, ← Fin.sum_univ_eq_sum_range] at h
      simp only [Nat.add_sub_add_right, Nat.sub_zero, Nat.sub_self] at h
      have hsum :
          (∑ i : Fin n, coeff (i.val + 1) S * coeff (n - i.val) S) =
            ∑ i : Fin n, sqrtCoeff (i.val + 1) * sqrtCoeff (n - i.val) := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [ih (i.val + 1) (by have := i.isLt; omega), ih (n - i.val) (by omega)]
      rw [coeff_zero_eq_constantCoeff_apply, S_const, hsum, coeff_R] at h
      rw [sqrtCoeff]
      linarith

private def initialS : List ℚ := [1, -1, -2, 0, -2, -2, -6, -10, -24, -48, -110, -238]

private theorem sqrtCoeff_small (n : ℕ) (hn : n < 12) :
    sqrtCoeff n = initialS[n]?.getD 0 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    interval_cases n
    all_goals
      rw [sqrtCoeff]
      norm_num [radicandCoeff, Fin.sum_univ_succ, ih, initialS]

private def numeratorCoeff (n : ℕ) : ℚ :=
  (if 2 ≤ n then sqrtCoeff (n - 2) else 0) -
  (if 3 ≤ n then sqrtCoeff (n - 3) else 0) -
  2 * (if 4 ≤ n then sqrtCoeff (n - 4) else 0) +
  (if n = 2 then -1 else 0) + (if n = 3 then 2 else 0) +
  (if n = 4 then 3 else 0) + (if n = 5 then -4 else 0)

-- The cubic denominator relates a coefficient to the preceding three.
private theorem coeff_F_relation (n : ℕ) :
    2 * coeff n F - 4 * (if 1 ≤ n then coeff (n - 1) F else 0) -
      6 * (if 2 ≤ n then coeff (n - 2) F else 0) +
      8 * (if 3 ≤ n then coeff (n - 3) F else 0) = numeratorCoeff n := by
  have h := congrArg (coeff n) E1
  simp only [map_add, map_sub, map_zero, coeff_C_mul_X_pow] at h
  simp only [mul_assoc, coeff_C_mul, coeff_X_pow_mul', coeff_S, one_mul] at h
  unfold numeratorCoeff
  linarith

private def initialF : List ℚ := [0, 0, 0, 0, 0, 0, 1, 2, 7, 16, 44, 106, 273, 672]

private theorem coeff_F_small (n : ℕ) (hn : n < 14) :
    coeff n F = initialF[n]?.getD 0 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have h := coeff_F_relation n
    interval_cases n <;>
      norm_num [numeratorCoeff, sqrtCoeff_small, initialS, initialF, ih] at h ⊢ <;>
      linarith

noncomputable def Mv (n : ℕ) : ℚ := ((n : ℚ) + 2) * a n + (-3 * (n : ℚ) - 3) * a (n - 1) + (-3 * (n : ℚ)) * a (n - 2)
      + (11 * (n : ℚ) - 11) * a (n - 3) + (2 * (n : ℚ) - 12) * a (n - 4)
      + (-8 * (n : ℚ) + 28) * a (n - 5)

private theorem base (n : ℕ) (h7 : 7 ≤ n) (h10 : n < 10) : Mv n = 0 := by
  interval_cases n <;> norm_num [Mv, a_eq, coeff_F_small, initialF]

theorem certQ (k : ℕ) : ((16 : ℚ)) * Mv (k + 7) + ((-12 : ℚ)) * Mv (k + 8) + ((-8 : ℚ)) * Mv (k + 9) + ((4 : ℚ)) * Mv (k + 10) = 0 := by
  unfold Mv
  rw [show k + 7 - 1 = k + 6 from by omega, show k + 7 - 2 = k + 5 from by omega, show k + 7 - 3 = k + 4 from by omega, show k + 7 - 4 = k + 3 from by omega, show k + 7 - 5 = k + 2 from by omega, show k + 8 - 1 = k + 7 from by omega, show k + 8 - 2 = k + 6 from by omega, show k + 8 - 3 = k + 5 from by omega, show k + 8 - 4 = k + 4 from by omega, show k + 8 - 5 = k + 3 from by omega, show k + 9 - 1 = k + 8 from by omega, show k + 9 - 2 = k + 7 from by omega, show k + 9 - 3 = k + 6 from by omega, show k + 9 - 4 = k + 5 from by omega, show k + 9 - 5 = k + 4 from by omega, show k + 10 - 1 = k + 9 from by omega, show k + 10 - 2 = k + 8 from by omega, show k + 10 - 3 = k + 7 from by omega, show k + 10 - 4 = k + 6 from by omega, show k + 10 - 5 = k + 5 from by omega]
  simp only [a_eq]
  have r1_48 := rel1 (k + 3)
  have r1_49 := rel1 (k + 4)
  have r1_50 := rel1 (k + 5)
  have r1_51 := rel1 (k + 6)
  have r1_52 := rel1 (k + 7)
  have r1_53 := rel1 (k + 8)
  have r2_46 := rel2 (k + 4)
  have r2_47 := rel2 (k + 5)
  have r2_48 := rel2 (k + 6)
  have r2_49 := rel2 (k + 7)
  have r2_50 := rel2 (k + 8)
  try simp only [Nat.add_assoc, Nat.reduceAdd] at r1_48 r1_49 r1_50 r1_51 r1_52 r1_53 r2_46 r2_47 r2_48 r2_49 r2_50 ⊢
  push_cast at r1_48 r1_49 r1_50 r1_51 r1_52 r1_53 r2_46 r2_47 r2_48 r2_49 r2_50 ⊢
  linear_combination ((56 : ℚ) + (-16 : ℚ) * ((k : ℚ) + 7) ^ 1) * r1_48 + ((-12 : ℚ) + (4 : ℚ) * ((k : ℚ) + 7) ^ 1) * r1_49 + ((22 : ℚ) * ((k : ℚ) + 7) ^ 1) * r1_50 + ((-10 : ℚ) + (-6 : ℚ) * ((k : ℚ) + 7) ^ 1) * r1_51 + ((-20 : ℚ) + (-6 : ℚ) * ((k : ℚ) + 7) ^ 1) * r1_52 + ((10 : ℚ) + (2 : ℚ) * ((k : ℚ) + 7) ^ 1) * r1_53 + ((4 : ℚ)) * r2_46 + ((4 : ℚ)) * r2_47 + ((-3 : ℚ)) * r2_48 + ((-2 : ℚ)) * r2_49 + ((1 : ℚ)) * r2_50

theorem Mv_zero : ∀ n : ℕ, 7 ≤ n → Mv n = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    by_cases hlt : n < 10
    · exact base n hn hlt
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 10 := ⟨n - 10, by omega⟩
      have hc := certQ k
      have h0 : Mv (k + 7) = 0 := ih _ (by omega) (by omega)
      have h1 : Mv (k + 8) = 0 := ih _ (by omega) (by omega)
      have h2 : Mv (k + 9) = 0 := ih _ (by omega) (by omega)
      have hq : ((4 : ℚ)) ≠ 0 := by
        have e : ((4 : ℚ)) = (4 : ℚ) := by ring
        rw [e]
        positivity
      have hm : ((4 : ℚ)) * Mv (k + 10) = 0 := by linear_combination hc - ((16 : ℚ)) * h0 - ((-12 : ℚ)) * h1 - ((-8 : ℚ)) * h2
      exact (mul_eq_zero.mp hm).resolve_left hq

theorem main' : ∀ n : ℕ, 7 ≤ n → ((n : ℚ) + 2) * a n + (-3 * (n : ℚ) - 3) * a (n - 1) + (-3 * (n : ℚ)) * a (n - 2)
      + (11 * (n : ℚ) - 11) * a (n - 3) + (2 * (n : ℚ) - 12) * a (n - 4)
      + (-8 * (n : ℚ) + 28) * a (n - 5) = 0 := fun n hn => Mv_zero n hn

end OMA.P_oeis_a026571

theorem OMA.solution : type_of% @OMA.S_oeis_a026571.main := OMA.P_oeis_a026571.main'
