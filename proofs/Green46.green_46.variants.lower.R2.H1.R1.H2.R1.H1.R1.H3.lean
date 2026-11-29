import OMAReductions.R_Green46_green_46_variants_lower_R2_H1_R1_H2_R1_H1_R1
import Mathlib

/-!
# Step H3 of reduction Erdos687.erdos_687.variants.fgkmt.R1.H1.R1.H2.R1.H1.R1

A one-dimensional Maynard weight with the required moments. For large `r` put
`L = log r`, `A = 8 L`, `s = r ^ (1/4)` and `g u = 1 / (1 + A u)` on `[0, s)`, `g = 0` elsewhere.
With `V = 1 + A s` the four integrals are explicit (fundamental theorem of calculus):
`∫ g² = (1 - 1/V) / A`, `∫ g = log V / A`, `∫ u g² = (log V + 1/V - 1) / A²`,
`∫ u² g² = (V - 2 log V - 1/V) / A³`. Since `s ≤ V ≤ r` for `r ≥ 1296` we have
`L/4 ≤ log V ≤ L`, which gives all five inequalities with `d₁ = 1/128`, `d₂ = 1/4`.
-/

open MeasureTheory Set Real Filter

namespace P36H3

lemma pos_of_mem {A T u : ℝ} (hA : 0 < A) (hT : 0 ≤ T) (hu : u ∈ Set.uIcc 0 T) :
    0 < 1 + A * u := by
  rw [Set.uIcc_of_le hT] at hu
  have := hu.1
  positivity

lemma hasDerivAt_lin (A u : ℝ) : HasDerivAt (fun u => 1 + A * u) A u := by
  simpa using ((hasDerivAt_id u).const_mul A).const_add 1

lemma cont_inv {A T : ℝ} (hA : 0 < A) (hT : 0 ≤ T) :
    ContinuousOn (fun u => (1 + A * u)⁻¹) (Set.uIcc 0 T) :=
  ContinuousOn.inv₀ (by fun_prop) (fun u hu => (pos_of_mem hA hT hu).ne')

lemma int0 {A T : ℝ} (hA : 0 < A) (hT : 0 ≤ T) :
    ∫ u in (0:ℝ)..T, (1 + A * u)⁻¹ = A⁻¹ * Real.log (1 + A * T) := by
  have hderiv : ∀ u ∈ Set.uIcc 0 T,
      HasDerivAt (fun u => A⁻¹ * Real.log (1 + A * u)) ((1 + A * u)⁻¹) u := by
    intro u hu
    have h2 := ((hasDerivAt_lin A u).log (pos_of_mem hA hT hu).ne').const_mul A⁻¹
    have hA0 : A ≠ 0 := hA.ne'
    have hp := (pos_of_mem hA hT hu).ne'
    refine h2.congr_deriv ?_
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((cont_inv hA hT).intervalIntegrable)]
  simp only [mul_zero, add_zero, Real.log_one]
  try ring

lemma int1 {A T : ℝ} (hA : 0 < A) (hT : 0 ≤ T) :
    ∫ u in (0:ℝ)..T, ((1 + A * u)⁻¹) ^ 2 = A⁻¹ * (1 - (1 + A * T)⁻¹) := by
  have hderiv : ∀ u ∈ Set.uIcc 0 T,
      HasDerivAt (fun u => -A⁻¹ * (1 + A * u)⁻¹) (((1 + A * u)⁻¹) ^ 2) u := by
    intro u hu
    have hp := (pos_of_mem hA hT hu).ne'
    have h2 := ((hasDerivAt_lin A u).inv hp).const_mul (-A⁻¹)
    have hA0 : A ≠ 0 := hA.ne'
    refine h2.congr_deriv ?_
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (((cont_inv hA hT).pow 2).intervalIntegrable)]
  simp only [mul_zero, add_zero, inv_one, mul_one]
  try ring

lemma int2 {A T : ℝ} (hA : 0 < A) (hT : 0 ≤ T) :
    ∫ u in (0:ℝ)..T, u * ((1 + A * u)⁻¹) ^ 2 =
      A⁻¹ ^ 2 * (Real.log (1 + A * T) + (1 + A * T)⁻¹ - 1) := by
  have hderiv : ∀ u ∈ Set.uIcc 0 T,
      HasDerivAt (fun u => A⁻¹ ^ 2 * (Real.log (1 + A * u) + (1 + A * u)⁻¹))
        (u * ((1 + A * u)⁻¹) ^ 2) u := by
    intro u hu
    have hp := (pos_of_mem hA hT hu).ne'
    have h2 := (((hasDerivAt_lin A u).log hp).add ((hasDerivAt_lin A u).inv hp)).const_mul
      (A⁻¹ ^ 2)
    have hA0 : A ≠ 0 := hA.ne'
    refine h2.congr_deriv ?_
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((continuousOn_id.mul ((cont_inv hA hT).pow 2)).intervalIntegrable)]
  simp only [mul_zero, add_zero, inv_one, Real.log_one]
  try ring

lemma int3 {A T : ℝ} (hA : 0 < A) (hT : 0 ≤ T) :
    ∫ u in (0:ℝ)..T, u ^ 2 * ((1 + A * u)⁻¹) ^ 2 =
      A⁻¹ ^ 3 * ((1 + A * T) - 2 * Real.log (1 + A * T) - (1 + A * T)⁻¹) := by
  have hderiv : ∀ u ∈ Set.uIcc 0 T,
      HasDerivAt (fun u => A⁻¹ ^ 3 * ((1 + A * u) - 2 * Real.log (1 + A * u) - (1 + A * u)⁻¹))
        (u ^ 2 * ((1 + A * u)⁻¹) ^ 2) u := by
    intro u hu
    have hp := (pos_of_mem hA hT hu).ne'
    have h2 := (((hasDerivAt_lin A u).sub (((hasDerivAt_lin A u).log hp).const_mul 2)).sub
      ((hasDerivAt_lin A u).inv hp)).const_mul (A⁻¹ ^ 3)
    have hA0 : A ≠ 0 := hA.ne'
    refine h2.congr_deriv ?_
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (((continuousOn_id.pow 2).mul ((cont_inv hA hT).pow 2)).intervalIntegrable)]
  simp only [mul_zero, add_zero, inv_one, Real.log_one]
  try ring

lemma integral_indicator_Ico (f : ℝ → ℝ) {T : ℝ} (hT : 0 ≤ T) :
    ∫ u, Set.indicator (Set.Ico 0 T) f u = ∫ u in (0:ℝ)..T, f u := by
  rw [integral_indicator measurableSet_Ico, intervalIntegral.integral_of_le hT,
    integral_Ico_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]

lemma final_ineqs {a w l L s A V : ℝ} (ha : 0 < a) (haL : a * L = 1 / 8) (haA : a * A = 1)
    (hw0 : 0 < w) (hw2 : w ≤ 1 / 2) (hlL : l ≤ L) (hlL4 : L / 4 ≤ l)
    (hVle : V ≤ 2 * (A * s)) (ha32 : a ≤ 1 / 32) (hs6 : 6 ≤ s) :
    (32 * L)⁻¹ ≤ a * (1 - w) ∧
    a ^ 2 * (l + w - 1) ≤ 1 / 4 * (a * (1 - w)) ∧
    a ^ 3 * (V - 2 * l - w) ≤ s ^ 2 * (a * (1 - w)) ∧
    1 / 128 * L * (a * (1 - w)) ≤ (a * l) ^ 2 ∧
    (a * l) ^ 2 ≤ 1 / 4 * L * (a * (1 - w)) := by
  have hL : L = 1 / (8 * a) := by field_simp; linarith
  have hLpos : 0 < L := by rw [hL]; positivity
  have hl0 : 0 ≤ l := by linarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have h32 : (32 * L)⁻¹ = a / 4 := by rw [hL]; field_simp; ring
    rw [h32]
    nlinarith
  · have h1 : a ^ 2 * l ≤ a ^ 2 * L := mul_le_mul_of_nonneg_left hlL (sq_nonneg a)
    have h2 : a ^ 2 * L = a / 8 := by
      have : a ^ 2 * L = a * (a * L) := by ring
      rw [this, haL]; ring
    have h3 : a ^ 2 * (w - 1) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (sq_nonneg a) (by linarith)
    have h4 : a / 8 ≤ 1 / 4 * (a * (1 - w)) := by nlinarith
    have h5 : a ^ 2 * (l + w - 1) = a ^ 2 * l + a ^ 2 * (w - 1) := by ring
    linarith
  · have h1 : a ^ 3 * (V - 2 * l - w) ≤ a ^ 3 * V := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith
    have h2 : a ^ 3 * V ≤ a ^ 3 * (2 * (A * s)) := mul_le_mul_of_nonneg_left hVle (by positivity)
    have h3 : a ^ 3 * (2 * (A * s)) = 2 * a ^ 2 * s := by
      have : a ^ 3 * (2 * (A * s)) = 2 * a ^ 2 * s * (a * A) := by ring
      rw [this, haA]; ring
    have hb : s ^ 2 * (a / 2) ≤ s ^ 2 * (a * (1 - w)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      nlinarith
    have hc : 2 * a ^ 2 * s ≤ s ^ 2 * (a / 2) := by
      have e : s ^ 2 * (a / 2) - 2 * a ^ 2 * s = a * s * (s / 2 - 2 * a) := by ring
      have hpos : 0 ≤ a * s * (s / 2 - 2 * a) := by
        apply mul_nonneg (by positivity)
        linarith
      linarith
    linarith
  · have h1 : 1 / 128 * L * (a * (1 - w)) = 1 / 1024 * (1 - w) := by
      have : 1 / 128 * L * (a * (1 - w)) = 1 / 128 * (a * L) * (1 - w) := by ring
      rw [this, haL]; ring
    have h2 : (a * (L / 4)) ^ 2 ≤ (a * l) ^ 2 := by
      apply pow_le_pow_left₀ (by positivity)
      exact mul_le_mul_of_nonneg_left hlL4 ha.le
    have h3 : (a * (L / 4)) ^ 2 = 1 / 1024 := by
      have : (a * (L / 4)) ^ 2 = (a * L) ^ 2 / 16 := by ring
      rw [this, haL]; norm_num
    rw [h1]
    nlinarith
  · have h1 : 1 / 4 * L * (a * (1 - w)) = 1 / 32 * (1 - w) := by
      have : 1 / 4 * L * (a * (1 - w)) = 1 / 4 * (a * L) * (1 - w) := by ring
      rw [this, haL]; ring
    have h2 : (a * l) ^ 2 ≤ (a * L) ^ 2 := by
      apply pow_le_pow_left₀ (by positivity)
      exact mul_le_mul_of_nonneg_left hlL ha.le
    rw [haL] at h2
    rw [h1]
    nlinarith

theorem main : OMA.R_Green46_green_46_variants_lower_R2_H1_R1_H2_R1_H1_R1.H3 := by
  refine ⟨1 / 128, 1 / 4, by norm_num, by norm_num, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop 1296] with r hr
  have hr1 : (1296 : ℝ) ≤ r := by exact_mod_cast hr
  have hr0 : (0 : ℝ) < r := by linarith
  set s : ℝ := (r : ℝ) ^ (1 / 4 : ℝ) with hs_def
  set L : ℝ := Real.log r with hL_def
  set A : ℝ := 8 * L with hA_def
  have hs0 : 0 < s := Real.rpow_pos_of_pos hr0 _
  have hs4 : s ^ 4 = r := by
    rw [hs_def, ← Real.rpow_natCast, ← Real.rpow_mul hr0.le]
    norm_num
  have hs2 : (r : ℝ) ^ (1 / 2 : ℝ) = s ^ 2 := by
    rw [hs_def, ← Real.rpow_natCast, ← Real.rpow_mul hr0.le]
    norm_num
  have hs6 : 6 ≤ s := by
    by_contra h
    push Not at h
    have h4 : s ^ 4 < 6 ^ 4 := by gcongr
    rw [hs4] at h4
    norm_num at h4
    linarith
  have hLs : L = 4 * Real.log s := by
    rw [hL_def, ← hs4, Real.log_pow]
    norm_num
  have hlogs_le : Real.log s ≤ s - 1 := Real.log_le_sub_one_of_pos hs0
  have hlogs_gt : 1 < Real.log s := by
    rw [Real.lt_log_iff_exp_lt hs0]
    have := Real.exp_one_lt_d9
    linarith
  have hL4 : 4 < L := by rw [hLs]; linarith
  have hL_le : L ≤ 4 * s := by rw [hLs]; linarith
  have hA32 : 32 < A := by rw [hA_def]; linarith
  have hApos : 0 < A := by linarith
  set V : ℝ := 1 + A * s with hV_def
  have hAs : 32 * 6 ≤ A * s := by nlinarith
  have hV_ge_s : s ≤ V := by rw [hV_def]; nlinarith
  have hV2 : 2 ≤ V := by rw [hV_def]; linarith
  have hV_le : V ≤ r := by
    rw [← hs4, hV_def, hA_def]
    have h1 : 8 * L * s ≤ 32 * s ^ 2 := by nlinarith
    nlinarith
  have hVpos : 0 < V := by linarith
  have hlogV_le : Real.log V ≤ L := Real.log_le_log hVpos hV_le
  have hlogV_ge : L / 4 ≤ Real.log V := by
    rw [hLs]
    have := Real.log_le_log hs0 hV_ge_s
    linarith
  -- the weight
  let g : ℝ → ℝ := Set.indicator (Set.Ico 0 s) (fun u => (1 + A * u)⁻¹)
  have e0 : (fun u => g u) = Set.indicator (Set.Ico 0 s) (fun u => (1 + A * u)⁻¹) := rfl
  have e1 : (fun u => (g u) ^ 2) = Set.indicator (Set.Ico 0 s) (fun u => ((1 + A * u)⁻¹) ^ 2) := by
    funext u
    simp only [g, Set.indicator_apply]
    split_ifs <;> simp
  have e2 : (fun u => u * (g u) ^ 2) =
      Set.indicator (Set.Ico 0 s) (fun u => u * ((1 + A * u)⁻¹) ^ 2) := by
    funext u
    simp only [g, Set.indicator_apply]
    split_ifs <;> simp
  have e3 : (fun u => u ^ 2 * (g u) ^ 2) =
      Set.indicator (Set.Ico 0 s) (fun u => u ^ 2 * ((1 + A * u)⁻¹) ^ 2) := by
    funext u
    simp only [g, Set.indicator_apply]
    split_ifs <;> simp
  have hγ : ∫ u : ℝ, (g u) ^ 2 = A⁻¹ * (1 - V⁻¹) := by
    rw [e1, integral_indicator_Ico _ hs0.le, int1 hApos hs0.le]
  have hα : ∫ u : ℝ, g u = A⁻¹ * Real.log V := by
    rw [e0, integral_indicator_Ico _ hs0.le, int0 hApos hs0.le]
  have hM1 : ∫ u : ℝ, u * (g u) ^ 2 = A⁻¹ ^ 2 * (Real.log V + V⁻¹ - 1) := by
    rw [e2, integral_indicator_Ico _ hs0.le, int2 hApos hs0.le]
  have hM2 : ∫ u : ℝ, u ^ 2 * (g u) ^ 2 = A⁻¹ ^ 3 * (V - 2 * Real.log V - V⁻¹) := by
    rw [e3, integral_indicator_Ico _ hs0.le, int3 hApos hs0.le]
  refine ⟨g, ?_, ?_, ?_, ?_, ?_⟩
  · -- measurability
    show Measurable (Set.indicator (Set.Ico 0 s) (fun u => (1 + A * u)⁻¹))
    exact Measurable.indicator (Measurable.inv (by fun_prop)) measurableSet_Ico
  · intro u
    simp only [g, Set.indicator_apply, Set.mem_Ico]
    split_ifs with h
    · have h1 : 1 ≤ 1 + A * u := by nlinarith [h.1]
      exact ⟨by positivity, inv_le_one_of_one_le₀ h1⟩
    · exact ⟨le_rfl, zero_le_one⟩
  · intro a ha b hb hab
    simp only [Set.mem_Ici] at ha hb
    show Set.indicator (Set.Ico 0 s) (fun u => (1 + A * u)⁻¹) b ≤
      Set.indicator (Set.Ico 0 s) (fun u => (1 + A * u)⁻¹) a
    by_cases hbs : b < s
    · have has : a < s := lt_of_le_of_lt hab hbs
      rw [Set.indicator_of_mem (show b ∈ Set.Ico 0 s from ⟨hb, hbs⟩),
        Set.indicator_of_mem (show a ∈ Set.Ico 0 s from ⟨ha, has⟩)]
      have hpa : 0 < 1 + A * a := by have := mul_nonneg hApos.le ha; linarith
      have hab' : 1 + A * a ≤ 1 + A * b := by have := mul_le_mul_of_nonneg_left hab hApos.le; linarith
      exact inv_anti₀ hpa hab'
    · rw [Set.indicator_of_notMem (show b ∉ Set.Ico 0 s from fun h => hbs h.2)]
      exact Set.indicator_nonneg (fun u hu => by have := mul_nonneg hApos.le hu.1; positivity) a
  · intro u hu
    simp only [g, Set.indicator_apply, Set.mem_Ico]
    split_ifs with h
    · exfalso
      rcases hu with hu | hu <;> linarith [h.1, h.2]
    · rfl
  · dsimp only
    rw [hγ, hα, hM1, hM2, hs2]
    have ha : 0 < A⁻¹ := inv_pos.mpr hApos
    have haL : A⁻¹ * L = 1 / 8 := by rw [hA_def]; field_simp
    have haA : A⁻¹ * A = 1 := inv_mul_cancel₀ hApos.ne'
    have hw0 : 0 < V⁻¹ := inv_pos.mpr hVpos
    have hw2 : V⁻¹ ≤ 1 / 2 := by
      rw [inv_le_comm₀ hVpos (by norm_num)]
      linarith
    have hVle : V ≤ 2 * (A * s) := by rw [hV_def]; linarith
    have ha32 : A⁻¹ ≤ 1 / 32 := by
      rw [inv_le_comm₀ hApos (by norm_num)]
      linarith
    exact final_ineqs ha haL haA hw0 hw2 hlogV_le hlogV_ge hVle ha32 hs6

end P36H3

theorem OMA.solution : OMA.R_Green46_green_46_variants_lower_R2_H1_R1_H2_R1_H1_R1.H3 :=
  P36H3.main
