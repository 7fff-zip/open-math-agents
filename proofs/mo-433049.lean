import OMAStatements.S_mo_433049
import Mathlib

open Filter MeasureTheory Set

namespace OMA.P_mo_433049

private theorem lower_bound (w : ℝ → ℝ) (b P : ℝ) (hP : 0 < P)
    (hw : ContDiff ℝ ⊤ w) (hb : 1 ≤ w b)
    (hout : ∀ x > b + 1 / P, w x = 0) (n : ℕ)
    (hi : Integrable (fun x ↦ |iteratedDeriv (n + 1) w x|)) :
    (P / 2) ^ n ≤ ∫ x : ℝ, |iteratedDeriv (n + 1) w x| := by
  let B := b + 2 / P
  have hB : b < B := lt_add_of_pos_right b (div_pos (by norm_num) hP)
  have hbB : b + 1 / P < B := by
    simpa only [add_comm] using add_lt_add_left (div_lt_div_of_pos_right (show (1 : ℝ) < 2 by norm_num) hP) b
  have hz : ∀ m, iteratedDeriv m w B = 0 := by
    intro m
    have he : w =ᶠ[nhds B] (fun _ ↦ 0) := by
      filter_upwards [Ioi_mem_nhds hbB] with x hx
      exact hout x hx
    rw [he.iteratedDeriv_eq m]
    exact iteratedDeriv_const_zero
  have hdiff (m : ℕ) : Differentiable ℝ (iteratedDeriv m w) :=
    ContDiff.differentiable_iteratedDeriv m hw (by simp)
  have hlower : ∀ m : ℕ, ∃ c ∈ Ico b B, (P / 2) ^ m ≤ |iteratedDeriv m w c| := by
    intro m
    induction m with
    | zero =>
      refine ⟨b, ⟨le_rfl, hB⟩, ?_⟩
      simpa [abs_of_nonneg (zero_le_one.trans hb)] using hb
    | succ m ih =>
      obtain ⟨c, hc, hcl⟩ := ih
      obtain ⟨d, hd, he⟩ :=
        exists_deriv_eq_slope (iteratedDeriv m w) hc.2
          (hdiff m).continuous.continuousOn (hdiff m).differentiableOn
      have hwidth : B - c ≤ 2 / P := by dsimp [B]; linarith [hc.1]
      have hD : 0 < B - c := sub_pos.mpr hc.2
      have hderiv : |iteratedDeriv (m + 1) w d| * (B - c) = |iteratedDeriv m w c| := by
        rw [iteratedDeriv_succ, he, hz, zero_sub, abs_div, abs_neg, abs_of_pos hD,
          div_mul_cancel₀ _ hD.ne']
      refine ⟨d, ⟨hc.1.trans hd.1.le, hd.2⟩, ?_⟩
      rw [pow_succ]
      have hh : (P / 2) ^ m ≤ |iteratedDeriv (m + 1) w d| * (2 / P) := by
        calc
          (P / 2) ^ m ≤ |iteratedDeriv m w c| := hcl
          _ = |iteratedDeriv (m + 1) w d| * (B - c) := hderiv.symm
          _ ≤ _ := mul_le_mul_of_nonneg_left hwidth (abs_nonneg _)
      calc
        (P / 2) ^ m * (P / 2) = (P / 2) ^ m / (2 / P) := by field_simp
        _ ≤ _ := (div_le_iff₀ (by positivity)).2 hh
  obtain ⟨c, hc, hl⟩ := hlower n
  have hcont₁ := ContDiff.continuous_iteratedDeriv (n + 1) hw (by simp)
  have hftc :
      (∫ x in c..B, iteratedDeriv (n + 1) w x) = -iteratedDeriv n w c := by
    rw [iteratedDeriv_succ]
    rw [intervalIntegral.integral_deriv_eq_sub (fun x _ ↦ hdiff n x)]
    · rw [hz, zero_sub]
    · rw [← iteratedDeriv_succ]
      exact hcont₁.intervalIntegrable c B
  calc
    (P / 2) ^ n ≤ |iteratedDeriv n w c| := hl
    _ = ‖∫ x in c..B, iteratedDeriv (n + 1) w x‖ := by rw [hftc, norm_neg, Real.norm_eq_abs]
    _ ≤ ∫ x in c..B, |iteratedDeriv (n + 1) w x| := by
      simpa only [Real.norm_eq_abs] using
        (intervalIntegral.norm_integral_le_integral_norm
          (f := iteratedDeriv (n + 1) w) (μ := volume) hc.2.le)
    _ ≤ ∫ x : ℝ, |iteratedDeriv (n + 1) w x| := by
      rw [intervalIntegral.integral_of_le hc.2.le]
      exact setIntegral_le_integral hi (Eventually.of_forall fun _ ↦ abs_nonneg _)

private theorem main : ∀ a b : ℝ, a ≤ b →
    ¬ ∃ (T : ℝ) (C : ℕ → ℝ), 0 < T ∧ (∀ n, 0 < C n) ∧
      ∀ᶠ P : ℝ in atTop, ∃ w : ℝ → ℝ,
        ContDiff ℝ ⊤ w ∧
        Function.support w ⊆ Set.Icc (a - 1 / P) (b + 1 / P) ∧
        (∀ x ∈ Set.Icc a b, 1 ≤ w x) ∧
        (∀ n, Integrable (fun x ↦ |iteratedDeriv n w x|) ∧
          (∫ x : ℝ, |iteratedDeriv n w x|) ≤ C n * P ^ T) := by
  intro a b hab h
  obtain ⟨T, C, _, _, h⟩ := h
  obtain ⟨n, hn⟩ := exists_nat_gt T
  have hlarge : ∀ᶠ P : ℝ in atTop, C (n + 1) * 2 ^ n < P ^ ((n : ℝ) - T) :=
    (tendsto_rpow_atTop (sub_pos.mpr hn)).eventually_gt_atTop _
  obtain ⟨P, ⟨w, hw, hsup, hplateau, hnorm⟩, hlarge, hP⟩ :=
    (h.and (hlarge.and (eventually_gt_atTop (0 : ℝ)))).exists
  have hout (x : ℝ) (hx : b + 1 / P < x) : w x = 0 := by
    by_contra hne
    exact (not_le_of_gt hx) (hsup hne).2
  obtain ⟨hi, hbound⟩ := hnorm (n + 1)
  have hlower := lower_bound w b P hP hw (hplateau b ⟨hab, le_rfl⟩) hout n hi
  have hpow := hlower.trans hbound
  rw [div_pow, div_le_iff₀ (by positivity : 0 < (2 : ℝ) ^ n)] at hpow
  have hsplit : P ^ n = P ^ T * P ^ ((n : ℝ) - T) := by
    rw [← Real.rpow_add hP, add_comm T, sub_add_cancel, Real.rpow_natCast]
  rw [hsplit, mul_comm (P ^ T), mul_right_comm] at hpow
  have hpos : 0 < P ^ T := Real.rpow_pos_of_pos hP _
  exact (not_lt_of_ge ((mul_le_mul_iff_left₀ hpos).mp (by
    simpa only [mul_assoc, mul_left_comm, mul_comm] using hpow))) hlarge

end OMA.P_mo_433049

theorem OMA.solution : type_of% @OMA.S_mo_433049.main := OMA.P_mo_433049.main
