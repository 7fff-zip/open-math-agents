import OMAReductions.R_oeis_a151800_R1
import Mathlib

namespace OMA.A151800H2

open Real Set

theorem rpow_form (x : ℝ) (hx : 0 < x) :
    x ^ (x ^ (1 / x)) = exp (log x * exp (log x / x)) := by
  rw [rpow_def_of_pos hx, rpow_def_of_pos hx, mul_one_div]

theorem low (x : ℝ) (hx : 0 < x) (hL : 0 ≤ log x) :
    x + log x ^ 2 ≤ exp (log x * exp (log x / x)) := by
  have hg : 1 + log x / x ≤ exp (log x / x) := by
    have := add_one_le_exp (log x / x); linarith
  have h1 : log x * (1 + log x / x) ≤ log x * exp (log x / x) :=
    mul_le_mul_of_nonneg_left hg hL
  have h2 : exp (log x * (1 + log x / x)) = x * exp (log x ^ 2 / x) := by
    rw [show log x * (1 + log x / x) = log x + log x ^ 2 / x by ring, exp_add, exp_log hx]
  have h3 : 1 + log x ^ 2 / x ≤ exp (log x ^ 2 / x) := by
    have := add_one_le_exp (log x ^ 2 / x); linarith
  have h4 : x * (1 + log x ^ 2 / x) = x + log x ^ 2 := by field_simp
  calc x + log x ^ 2 = x * (1 + log x ^ 2 / x) := h4.symm
    _ ≤ x * exp (log x ^ 2 / x) := mul_le_mul_of_nonneg_left h3 hx.le
    _ = exp (log x * (1 + log x / x)) := h2.symm
    _ ≤ exp (log x * exp (log x / x)) := exp_le_exp.mpr h1

theorem hd (x : ℝ) (hx : 0 < x) :
    HasDerivAt (fun y => exp (log y * exp (log y / y)) - y)
      (exp (log x * exp (log x / x)) *
        (x⁻¹ * exp (log x / x) + log x * (exp (log x / x) * ((x⁻¹ * x - log x * 1) / x ^ 2))) - 1) x := by
  have h1 := hasDerivAt_log hx.ne'
  have h2 := h1.div (hasDerivAt_id' x) hx.ne'
  have h3 := h2.exp
  have h4 := h1.mul h3
  have h5 := h4.exp
  exact h5.sub (hasDerivAt_id' x)

theorem log_gt_one (x : ℝ) (hx : 4 ≤ x) : 1 < log x := by
  rw [lt_log_iff_exp_lt (by linarith)]
  have := exp_one_lt_d9
  linarith

theorem cube_bound (x : ℝ) (hx : 0 < x) (hL : 0 ≤ log x) : log x ^ 3 ≤ 3 / 2 * x := by
  set L := log x with hLdef
  have he := exp_one_gt_d9
  have h1 : exp 1 * (L / 3) ≤ exp (L / 3) := by
    have := add_one_le_exp (L / 3 - 1)
    rw [exp_sub] at this
    have hpos := exp_pos 1
    rw [le_div_iff₀ hpos] at this
    nlinarith
  have h2 : (27 / 10 : ℝ) * (L / 3) ≤ exp (L / 3) := by
    have : (27 / 10 : ℝ) * (L / 3) ≤ exp 1 * (L / 3) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    linarith
  have h3 : exp (L / 3) ^ 3 = x := by
    rw [← exp_nat_mul]; push_cast
    rw [show (3 : ℝ) * (L / 3) = L by ring, hLdef, exp_log hx]
  have h4 : ((27 / 10 : ℝ) * (L / 3)) ^ 3 ≤ exp (L / 3) ^ 3 :=
    pow_le_pow_left₀ (by positivity) h2 3
  rw [h3] at h4
  nlinarith

theorem sq_bound (x : ℝ) (hx : 0 < x) (hL : 0 ≤ log x) : log x ^ 2 ≤ x := by
  set L := log x with hLdef
  have he := exp_one_gt_d9
  have h1 : exp 1 * (L / 2) ≤ exp (L / 2) := by
    have := add_one_le_exp (L / 2 - 1)
    rw [exp_sub] at this
    have hpos := exp_pos 1
    rw [le_div_iff₀ hpos] at this
    nlinarith
  have h2 : (27 / 10 : ℝ) * (L / 2) ≤ exp (L / 2) := by
    have : (27 / 10 : ℝ) * (L / 2) ≤ exp 1 * (L / 2) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    linarith
  have h3 : exp (L / 2) ^ 2 = x := by
    rw [← exp_nat_mul]; push_cast
    rw [show (2 : ℝ) * (L / 2) = L by ring, hLdef, exp_log hx]
  have h4 : ((27 / 10 : ℝ) * (L / 2)) ^ 2 ≤ exp (L / 2) ^ 2 :=
    pow_le_pow_left₀ (by positivity) h2 2
  rw [h3] at h4
  nlinarith

theorem deriv_nonneg (x : ℝ) (hx : 4 < x) :
    0 ≤ exp (log x * exp (log x / x)) *
        (x⁻¹ * exp (log x / x) + log x * (exp (log x / x) * ((x⁻¹ * x - log x * 1) / x ^ 2))) - 1 := by
  have hx0 : 0 < x := by linarith
  have hL1 := log_gt_one x hx.le
  have hL0 : 0 ≤ log x := by linarith
  have hc := cube_bound x hx0 hL0
  have hs := sq_bound x hx0 hL0
  have hLx : log x ≤ x := by have := log_le_sub_one_of_pos hx0; linarith
  have hh := low x hx0 hL0
  set L := log x with hLdef
  set g := exp (L / x) with hgdef
  set h := exp (L * g) with hhdef
  have hg : 1 + L / x ≤ g := by have := add_one_le_exp (L / x); linarith
  have hinner : x⁻¹ * g + L * (g * ((x⁻¹ * x - L * 1) / x ^ 2)) = g * (x + L - L ^ 2) / x ^ 2 := by
    field_simp
    ring
  rw [hinner]
  have hD : 0 ≤ x + L - L ^ 2 := by linarith
  have hgx : (x + L) / x ≤ g := by
    have : (x + L) / x = 1 + L / x := by field_simp
    linarith
  have hpoly : x ^ 3 ≤ (x + L ^ 2) * (x + L) * (x + L - L ^ 2) := by
    have e1 : x * L ^ 3 ≤ x * (3 / 2 * x) := mul_le_mul_of_nonneg_left hc hx0.le
    have e2 : L * L ^ 3 ≤ L * (3 / 2 * x) := mul_le_mul_of_nonneg_left hc hL0
    have e3 : x * L ≤ x * x := mul_le_mul_of_nonneg_left hLx hx0.le
    have inner : 0 ≤ 2 * x ^ 2 + x * L + x * L ^ 2 - x * L ^ 3 + L ^ 3 - L ^ 4 := by
      nlinarith [sq_nonneg L, mul_nonneg hx0.le (sq_nonneg L), pow_nonneg hL0 3]
    have : (x + L ^ 2) * (x + L) * (x + L - L ^ 2) - x ^ 3 =
        L * (2 * x ^ 2 + x * L + x * L ^ 2 - x * L ^ 3 + L ^ 3 - L ^ 4) := by ring
    nlinarith [mul_nonneg hL0 inner]
  have hgpos : 0 < g := exp_pos _
  have hstep : (x + L ^ 2) * ((x + L) / x) * (x + L - L ^ 2) ≤ h * g * (x + L - L ^ 2) := by
    apply mul_le_mul_of_nonneg_right _ hD
    exact mul_le_mul hh hgx (by positivity) (by positivity)
  have hfinal : x ^ 2 ≤ h * g * (x + L - L ^ 2) := by
    have : (x + L ^ 2) * ((x + L) / x) * (x + L - L ^ 2) =
        (x + L ^ 2) * (x + L) * (x + L - L ^ 2) / x := by field_simp
    rw [this] at hstep
    have : x ^ 2 ≤ (x + L ^ 2) * (x + L) * (x + L - L ^ 2) / x := by
      rw [le_div_iff₀ hx0]; nlinarith
    linarith
  have : 1 ≤ h * (g * (x + L - L ^ 2) / x ^ 2) := by
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
    linarith
  linarith

end OMA.A151800H2

open OMA.A151800H2 Real Set in
theorem OMA.solution : OMA.R_oeis_a151800_R1.H2 := by
  refine ⟨?_, ?_⟩
  · have hF : MonotoneOn (fun y => exp (log y * exp (log y / y)) - y) (Ici 4) := by
      apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 4)
      · intro x hx
        exact (hd x (by simp at hx; linarith)).continuousAt.continuousWithinAt
      · intro x hx
        rw [interior_Ici] at hx
        exact (hd x (by simp at hx; linarith)).hasDerivWithinAt
      · intro x hx
        rw [interior_Ici] at hx
        exact deriv_nonneg x hx
    intro a ha b hb hab
    have ha0 : 0 < a := by simp at ha; linarith
    have hb0 : 0 < b := by simp at hb; linarith
    have := hF ha hb hab
    simp only at this ⊢
    rw [rpow_form a ha0, rpow_form b hb0]
    exact this
  · rw [rpow_form 4 (by norm_num)]
    have hL := log_gt_one 4 le_rfl
    have := low 4 (by norm_num) (by linarith)
    nlinarith
