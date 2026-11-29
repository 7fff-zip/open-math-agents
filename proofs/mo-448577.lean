import OMAStatements.S_mo_448577

open MeasureTheory Set
open scoped Interval

namespace DoubleWell

open OMA.S_mo_448577

def parameters (M : ℝ) : Fin 2 → ℝ × ℝ := ![(0, 0), (M, 0)]

noncomputable def density (M θ : ℝ) : ℝ := Real.exp (M * Real.cos (2 * θ))

lemma weight_parameters (M θ : ℝ) : weight (parameters M) θ = density M θ := by
  norm_num [weight, parameters, density, Fin.sum_univ_two]

noncomputable def Z (M : ℝ) : ℝ := ∫ θ in 0..(2 * Real.pi), density M θ

noncomputable def avg (M : ℝ) (g : ℝ → ℝ) : ℝ :=
  (∫ θ in 0..(2 * Real.pi), density M θ * g θ) / Z M

lemma mean_eq_avg (M : ℝ) (g : ℝ → ℝ) : mean (parameters M) g = avg M g := by
  simp only [mean, avg, Z, weight_parameters]

lemma density_continuous (M : ℝ) : Continuous (density M) := by
  unfold density
  fun_prop

lemma Z_pos (M : ℝ) : 0 < Z M :=
  intervalIntegral.integral_pos (by positivity) (density_continuous M).continuousOn
    (fun θ _ ↦ (Real.exp_pos _).le) ⟨0, ⟨le_rfl, by positivity⟩, Real.exp_pos _⟩

lemma avg_mono (M : ℝ) {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hfg : ∀ θ, f θ ≤ g θ) : avg M f ≤ avg M g := by
  unfold avg
  apply div_le_div_of_nonneg_right _ (Z_pos M).le
  apply intervalIntegral.integral_mono_on (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
    (((density_continuous M).mul hf).intervalIntegrable _ _)
    (((density_continuous M).mul hg).intervalIntegrable _ _)
  exact fun θ _ ↦ mul_le_mul_of_nonneg_left (hfg θ) (Real.exp_pos _).le

lemma avg_const (M c : ℝ) : avg M (fun _ ↦ c) = c := by
  unfold avg
  simp_rw [mul_comm (density M _) c, intervalIntegral.integral_const_mul]
  exact mul_div_cancel_right₀ _ (Z_pos M).ne'

lemma avg_scale (M c : ℝ) (f : ℝ → ℝ) :
    avg M (fun θ ↦ c * f θ) = c * avg M f := by
  unfold avg
  simp_rw [mul_left_comm (density M _) c, intervalIntegral.integral_const_mul, mul_div_assoc]

lemma avg_add (M : ℝ) {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    avg M (fun θ ↦ f θ + g θ) = avg M f + avg M g := by
  unfold avg
  simp_rw [mul_add]
  have hadd := intervalIntegral.integral_add
    (((density_continuous M).mul hf).intervalIntegrable (μ := volume) 0 (2 * Real.pi))
    (((density_continuous M).mul hg).intervalIntegrable (μ := volume) 0 (2 * Real.pi))
  simp only [Pi.mul_apply] at hadd
  rw [hadd, add_div]

lemma avg_cos_zero (M : ℝ) : avg M Real.cos = 0 := by
  let F := fun θ ↦ density M θ * Real.cos θ
  have hF : Continuous F := (density_continuous M).mul Real.continuous_cos
  have hanti (θ : ℝ) : F (θ + Real.pi) = -F θ := by
    simp only [F, density, Real.cos_add_pi, mul_neg, show
      2 * (θ + Real.pi) = 2 * θ + 2 * Real.pi by ring, Real.cos_add_two_pi]
  have hshift : (∫ θ in Real.pi..(2 * Real.pi), F θ) =
      -(∫ θ in 0..Real.pi, F θ) := by
    calc
      _ = ∫ θ in (0 : ℝ)..Real.pi, F (θ + Real.pi) := by
        simpa only [zero_add, two_mul] using
          (intervalIntegral.integral_comp_add_right (a := 0) (b := Real.pi) F Real.pi).symm
      _ = _ := by simp only [hanti, intervalIntegral.integral_neg]
  change (∫ θ in 0..(2 * Real.pi), F θ) / Z M = 0
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hF.intervalIntegrable 0 Real.pi) (hF.intervalIntegrable Real.pi (2 * Real.pi)),
    hshift, add_neg_cancel, zero_div]

noncomputable def test (θ : ℝ) : ℝ := (1 + Real.cos θ) / 2

lemma test_nonneg (θ : ℝ) : 0 ≤ test θ := by
  unfold test
  linarith [Real.neg_one_le_cos θ]

lemma test_smooth : ContDiff ℝ ⊤ test := by unfold test; fun_prop

lemma test_deriv (θ : ℝ) : deriv test θ = -Real.sin θ / 2 := by
  unfold test
  simp [neg_div]

lemma test_square (θ : ℝ) :
    test θ ^ 2 = 1 / 2 + (1 / 2) * Real.cos θ + (-1 / 4) * Real.sin θ ^ 2 := by
  unfold test
  nlinarith [Real.sin_sq_add_cos_sq θ]

lemma test_log_lower (θ : ℝ) :
    (-1 / 2) * Real.sin θ ^ 2 ≤ test θ ^ 2 * Real.log (test θ ^ 2) := by
  rcases (test_nonneg θ).lt_or_eq with h | h
  · have hb := mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos h)
      (show 0 ≤ 2 * test θ ^ 2 by positivity)
    have : 2 * test θ ^ 2 * (1 - (test θ)⁻¹) = -(Real.sin θ ^ 2 / 2) := by
      field_simp
      unfold test
      nlinarith [Real.sin_sq_add_cos_sq θ]
    rw [Real.log_pow]
    push_cast
    linarith
  · rw [← h, zero_pow (by norm_num : (2 : ℕ) ≠ 0), zero_mul]
    nlinarith [sq_nonneg (Real.sin θ)]

lemma avg_sin_small {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) :
    ∃ M : ℝ, avg M (fun θ ↦ Real.sin θ ^ 2) ≤ η := by
  let a := η / 4
  let M := 8 * Real.pi / (a * η ^ 2)
  have ha : 0 < a := by dsimp [a]; positivity
  have hM : 0 < M := by dsimp [M]; positivity
  have ha2 : a ≤ 2 * Real.pi := by dsimp [a]; linarith [Real.pi_gt_three]
  have hi : a * Real.exp (M * (1 - η / 2)) ≤ Z M := by
    calc
      _ = ∫ _ in (0 : ℝ)..a, Real.exp (M * (1 - η / 2)) := by
        simp [intervalIntegral.integral_const, smul_eq_mul]
      _ ≤ ∫ θ in (0 : ℝ)..a, density M θ := by
        apply intervalIntegral.integral_mono_on ha.le
          (continuous_const.intervalIntegrable _ _) ((density_continuous M).intervalIntegrable _ _)
        intro θ hθ
        refine Real.exp_le_exp.2 ?_
        rw [Real.cos_two_mul_eq_one_sub]
        have hθ1 : θ ≤ 1 := by dsimp [a] at hθ; linarith [hθ.2]
        have hθs : Real.sin θ ^ 2 ≤ η / 4 := by
          calc
            Real.sin θ ^ 2 ≤ θ ^ 2 := Real.sin_sq_le_sq
            _ ≤ θ := by nlinarith [mul_nonneg hθ.1 (sub_nonneg.mpr hθ1)]
            _ ≤ η / 4 := hθ.2
        exact mul_le_mul_of_nonneg_left (by linarith) hM.le
      _ ≤ _ := intervalIntegral.integral_mono_interval (f := density M) le_rfl ha.le ha2
        (Filter.Eventually.of_forall fun θ ↦ (Real.exp_pos _).le)
        ((density_continuous M).intervalIntegrable _ _)
  have hpoint (θ : ℝ) : density M θ * (Real.sin θ ^ 2) ≤
      (η / 2) * density M θ + Real.exp (M * (1 - η)) := by
    by_cases hs : Real.sin θ ^ 2 ≤ η / 2
    · have h := mul_le_mul_of_nonneg_left hs (Real.exp_pos (M * Real.cos (2 * θ))).le
      dsimp [density]
      linarith [Real.exp_pos (M * (1 - η))]
    · have hw : density M θ ≤ Real.exp (M * (1 - η)) :=
        Real.exp_le_exp.2 (by
          rw [Real.cos_two_mul_eq_one_sub]
          exact mul_le_mul_of_nonneg_left (by linarith) hM.le)
      exact (mul_le_of_le_one_right (Real.exp_pos _).le
        (by nlinarith [Real.sin_sq_add_cos_sq θ])).trans
        (hw.trans (le_add_of_nonneg_left (by unfold density; positivity)))
  have hInt : (∫ θ in 0..(2 * Real.pi), density M θ * (Real.sin θ ^ 2)) ≤
      (η / 2) * Z M + 2 * Real.pi * Real.exp (M * (1 - η)) := by
    calc
      _ ≤ ∫ θ in 0..(2 * Real.pi), (η / 2) * density M θ + Real.exp (M * (1 - η)) :=
        intervalIntegral.integral_mono_on (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
          (((density_continuous M).mul (show Continuous (fun θ ↦ Real.sin θ ^ 2) by
            fun_prop)).intervalIntegrable _ _)
          ((((density_continuous M).const_mul (η / 2)).add
            (continuous_const : Continuous (fun _ : ℝ ↦ Real.exp (M * (1 - η))))).intervalIntegrable _ _)
          (fun θ _ ↦ hpoint θ)
      _ = _ := by
        rw [intervalIntegral.integral_add (((density_continuous M).const_mul (η / 2)).intervalIntegrable _ _)
          (continuous_const.intervalIntegrable _ _), intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const]
        simp [Z, smul_eq_mul]
  have hpoly : 2 * Real.pi = (η / 2) * a * (M * η / 2) := by
    dsimp only [M]
    field_simp
    ring
  have hTail : 2 * Real.pi * Real.exp (M * (1 - η)) ≤ (η / 2) * Z M := by
    calc
      _ ≤ ((η / 2) * a * Real.exp (M * η / 2)) * Real.exp (M * (1 - η)) :=
        mul_le_mul_of_nonneg_right (hpoly ▸ mul_le_mul_of_nonneg_left
          (by linarith [Real.add_one_le_exp (M * η / 2)]) (by positivity)) (Real.exp_pos _).le
      _ = (η / 2) * (a * Real.exp (M * (1 - η / 2))) := by
        rw [mul_assoc ((η / 2) * a), ← Real.exp_add,
          show M * η / 2 + M * (1 - η) = M * (1 - η / 2) by ring, mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_left hi (by positivity)
  refine ⟨M, (div_le_iff₀ (Z_pos M)).mpr ?_⟩
  linarith

end DoubleWell

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_448577.main) := by
  open DoubleWell OMA.S_mo_448577 in
  intro h
  obtain ⟨C, hC, h⟩ := h 2 (by norm_num)
  let η := min 1 (Real.log 2 / (2 * (C + 2)))
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hη : 0 < η := lt_min one_pos (by positivity)
  have hη1 : η ≤ 1 := min_le_left _ _
  obtain ⟨M, hM⟩ := avg_sin_small hη hη1
  let q := avg M (fun θ ↦ Real.sin θ ^ 2)
  let m := avg M (fun θ ↦ test θ ^ 2)
  have hq0 : 0 ≤ q := by
    rw [← avg_const M 0]
    exact avg_mono M continuous_const (by fun_prop) (fun _ ↦ sq_nonneg _)
  have hq1 : q ≤ 1 := hM.trans hη1
  have hm_eq : m = 1 / 2 - q / 4 := by
    unfold m
    simp_rw [test_square]
    rw [avg_add M (by fun_prop) (by fun_prop), avg_add M continuous_const (by fun_prop),
      avg_const, avg_scale, avg_scale, avg_cos_zero]
    change 1 / 2 + 1 / 2 * 0 + (-1 / 4) * q = 1 / 2 - q / 4
    ring
  have hm0 : 0 < m := by linarith
  have hml : 1 / 4 ≤ m := by linarith
  have hmh : m ≤ 1 / 2 := by linarith
  have hlog : Real.log m ≤ -Real.log 2 := by
    have hh := Real.log_le_log hm0 hmh
    simpa only [one_div, Real.log_inv] using hh
  have hmlog : (Real.log 2) / 4 ≤ -(m * Real.log m) := by
    nlinarith [mul_le_mul_of_nonneg_left hlog hm0.le,
      mul_le_mul_of_nonneg_right hml hl2.le]
  have hlow : (-1 / 2) * q ≤ avg M (fun θ ↦ test θ ^ 2 * Real.log (test θ ^ 2)) := by
    rw [← avg_scale]
    exact avg_mono M (by fun_prop) (Real.continuous_mul_log.comp (by
      exact test_smooth.continuous.pow 2)) test_log_lower
  have htest := h (parameters M) test test_smooth
  simp only [entropy, mean_eq_avg, test_deriv] at htest
  have henergy : avg M (fun θ ↦ (-Real.sin θ / 2) ^ 2) = q / 4 := by
    have heq (θ : ℝ) : (-Real.sin θ / 2) ^ 2 = (1 / 4) * Real.sin θ ^ 2 := by ring
    simp_rw [heq, avg_scale]
    change 1 / 4 * q = q / 4
    ring
  rw [henergy] at htest
  change _ - m * Real.log m ≤ C * (q / 4) at htest
  have hqC : q * (C + 2) ≤ Real.log 2 / 2 := by
    have hb : q ≤ Real.log 2 / (2 * (C + 2)) := hM.trans (min_le_right _ _)
    have hc := (le_div_iff₀ (show 0 < 2 * (C + 2) by positivity)).mp hb
    linarith
  nlinarith
