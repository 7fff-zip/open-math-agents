import OMAStatements.S_mse_4452078
import Mathlib

-- Original disproof: @lucasfreund2-cmd; prior shortenings: @Hyvok and @nerotulip90.
-- Retains the reciprocal mean-value argument, using one shared eventual threshold.
open Filter Set in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mse_4452078.main) := by
  rintro ⟨f, x₀, hd, hm, hl⟩
  obtain ⟨t, ht⟩ := eventually_atTop.1
    ((eventually_gt_atTop x₀).and (hl.eventually_ge_atTop 1))
  have h0 x (hx : t ≤ x) : f x ≠ 0 := by
    intro e
    have h := (ht x hx).2
    simp [e] at h
    linarith
  have hD x (hx : t ≤ x) :=
    (hd x (ht x hx).1).hasDerivAt.inv (h0 x hx)
  let x := t + 2 * |(f t)⁻¹| + 1
  have hx : t < x := by dsimp [x]; linarith [abs_nonneg (f t)⁻¹]
  obtain ⟨c, hc, e⟩ := exists_hasDerivAt_eq_slope (fun x => (f x)⁻¹) _ hx
    (fun y hy => (hD y hy.1).continuousAt.continuousWithinAt) fun y hy => hD y hy.1.le
  have := mul_le_mul_of_nonneg_right (ht c hc.1.le).2 (sub_nonneg.2 hx.le)
  have : |(f x)⁻¹| ≤ |(f t)⁻¹| := by
    rw [abs_inv, abs_inv]
    exact inv_anti₀ (abs_pos.2 (h0 t le_rfl)) (hm hx.le)
  rw [eq_div_iff (sub_pos.2 hx).ne', neg_div] at e
  have := neg_abs_le (f x)⁻¹
  dsimp [x] at *
  linarith [le_abs_self (f t)⁻¹]
