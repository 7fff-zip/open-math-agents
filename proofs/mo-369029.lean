import OMAStatements.S_mo_369029
import Mathlib

-- f x = ε arctan (x / ε) is smooth with f' x = 1 / (1 + (x/ε)²), so f' 0 = 1 and 0 ≤ f' ≤ 1.
-- Hence ∫_{-1}^{1} (f')² ≤ ∫_{-1}^{1} f' = f 1 - f (-1) = 2 ε arctan (1/ε) ≤ π ε, which is
-- small for small ε, so no constant M' can work.

namespace OMA.P369029

open Real

noncomputable def f (ε : ℝ) (x : ℝ) : ℝ := ε * arctan (x / ε)

noncomputable def d (ε : ℝ) (x : ℝ) : ℝ := 1 / (1 + (x / ε) ^ 2)

theorem hasDeriv {ε : ℝ} (hε : 0 < ε) (x : ℝ) : HasDerivAt (f ε) (d ε x) x := by
  have h := ((hasDerivAt_arctan (x / ε)).comp x ((hasDerivAt_id x).div_const ε)).const_mul ε
  refine h.congr_deriv ?_
  simp only [d, id]
  field_simp

theorem deriv_eq {ε : ℝ} (hε : 0 < ε) : deriv (f ε) = d ε :=
  funext fun x => (hasDeriv hε x).deriv

theorem smooth (ε : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (f ε) :=
  contDiff_const.mul (contDiff_arctan.comp (contDiff_id.div_const ε))

theorem d_nonneg (ε x : ℝ) : 0 ≤ d ε x := by unfold d; positivity

theorem d_le_one (ε x : ℝ) : d ε x ≤ 1 := by
  unfold d
  rw [div_le_one (by positivity)]
  nlinarith [sq_nonneg (x / ε)]

theorem d_cont {ε : ℝ} (hε : 0 < ε) : Continuous (d ε) := by
  unfold d
  exact continuous_const.div (by fun_prop) (fun x => by positivity)

theorem bound {ε : ℝ} (hε : 0 < ε) : ∫ x in (-1 : ℝ)..1, (d ε x) ^ 2 ≤ π * ε := by
  have h1 : ∫ x in (-1 : ℝ)..1, (d ε x) ^ 2 ≤ ∫ x in (-1 : ℝ)..1, d ε x := by
    apply intervalIntegral.integral_mono_on (by norm_num)
    · exact ((d_cont hε).pow 2).intervalIntegrable _ _
    · exact (d_cont hε).intervalIntegrable _ _
    · intro x _
      nlinarith [d_nonneg ε x, d_le_one ε x]
  have h2 : ∫ x in (-1 : ℝ)..1, d ε x = f ε 1 - f ε (-1) := by
    rw [← deriv_eq hε]
    apply intervalIntegral.integral_deriv_eq_sub
    · intro x _
      exact (hasDeriv hε x).differentiableAt
    · rw [deriv_eq hε]
      exact (d_cont hε).intervalIntegrable _ _
  have h3 : f ε 1 - f ε (-1) ≤ π * ε := by
    simp only [f, neg_div, arctan_neg]
    have := arctan_lt_pi_div_two (1 / ε)
    nlinarith
  linarith

end OMA.P369029

open OMA.P369029 Real in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_369029.main) := by
  rintro ⟨M, hM⟩
  set ε : ℝ := 1 / (π * (M ^ 2 + 1)) with hεdef
  have hε : 0 < ε := by positivity
  have h := hM (f ε) (smooth ε)
  rw [deriv_eq hε] at h
  have h0 : d ε 0 = 1 := by simp [d]
  rw [h0, abs_one] at h
  have hb := bound hε
  have hpe : π * ε = 1 / (M ^ 2 + 1) := by
    rw [hεdef]; field_simp
  set I := ∫ x in (-1 : ℝ)..1, (d ε x) ^ 2
  have hI0 : 0 ≤ I := intervalIntegral.integral_nonneg (by norm_num) (fun x _ => sq_nonneg _)
  have hs : M * Real.sqrt I ≤ |M| * Real.sqrt I :=
    mul_le_mul_of_nonneg_right (le_abs_self M) (Real.sqrt_nonneg _)
  have hsq : (|M| * Real.sqrt I) ^ 2 < 1 := by
    rw [mul_pow, sq_abs, Real.sq_sqrt hI0]
    have : M ^ 2 * I ≤ M ^ 2 * (1 / (M ^ 2 + 1)) :=
      mul_le_mul_of_nonneg_left (hpe ▸ hb) (sq_nonneg M)
    have : M ^ 2 * (1 / (M ^ 2 + 1)) < 1 := by
      rw [mul_one_div, div_lt_one (by positivity)]; linarith
    linarith
  have hpos : 0 ≤ |M| * Real.sqrt I := by positivity
  nlinarith
