import OMAStatements.S_mo_452863

open OMA.S_mo_452863

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_452863.main := by
  constructor
  · intro Ω _ μ p q f hpq hp hq _ _ hfp hfq h2
    let D := mean μ p f - mean μ q f
    let V := ∫ x, |p x - q x| ∂μ
    let M := ∫ x, f x ^ 2 * (p x + q x) ∂μ
    have hab : Integrable (fun x => |p x - q x|) μ := (hp.sub hq).abs
    have H (t : ℝ) : 0 ≤ V * (t*t) + (2*D)*t + M := by
      have hd : Integrable (fun x => f x * p x - f x * q x) μ := hfp.sub hfq
      have hab' : Integrable (fun x => |p x-q x| *(t*t)) μ := hab.mul_const _
      have hd' : Integrable (fun x => (f x*p x-f x*q x)*(2*t)) μ := hd.mul_const _
      have hsum : Integrable (fun x => |p x-q x| *(t*t) + (f x*p x-f x*q x)*(2*t)) μ := hab'.add hd'
      have h := integral_nonneg_of_ae (μ := μ) (f := fun x =>
        |p x - q x| * (t*t) + (f x * p x - f x * q x) * (2*t) + f x^2*(p x + q x)) ?_
      · rw [integral_add hsum h2, integral_add hab' hd',
          integral_mul_const, integral_mul_const, integral_sub hfp hfq] at h
        dsimp [D,V,M,mean]
        linarith only [h]
      · filter_upwards [hpq] with x hx
        change (0 : ℝ) ≤ _
        rcases le_total (p x) (q x) with h | h
        · rw [abs_of_nonpos (sub_nonpos.mpr h)]
          nlinarith only [mul_nonneg (sub_nonneg.mpr h) (sq_nonneg (t-f x)),
            mul_nonneg hx.1 (sq_nonneg (f x))]
        · rw [abs_of_nonneg (sub_nonneg.mpr h)]
          nlinarith only [mul_nonneg (sub_nonneg.mpr h) (sq_nonneg (t+f x)),
            mul_nonneg hx.2 (sq_nonneg (f x))]
    have h := discrim_le_zero H
    change D^2 ≤ 2 * (V/2) * M
    dsimp [discrim] at h
    nlinarith only [h]
  · intro e he he1
    constructor
    · simp [tv, masses, abs_of_pos he]
    · intro K
      let r := |K| / e + 1
      have hr : 0 < r := by dsimp [r]; positivity
      refine ⟨fun b => if b then r else 0, ?_, ?_⟩
      · intro i j
        cases i <;> cases j <;> simp [ne_of_gt hr, ne_of_lt hr]
      · have hr₁ : 1 ≤ r := by dsimp [r]; linarith [div_nonneg (abs_nonneg K) he.le]
        have hKr : K < e * r := by
          have hh : e * r = |K| + e := by dsimp [r]; field_simp
          linarith [le_abs_self K]
        have hh : e * r ≤ r^2 * e := by nlinarith [mul_nonneg he.le (mul_nonneg hr.le (sub_nonneg.mpr hr₁))]
        simpa [mean, masses, abs_of_nonneg (mul_nonneg (sq_nonneg r) he.le)] using hKr.trans_le hh
