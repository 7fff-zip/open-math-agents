import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R2_H2_R1_H2_R1
import Mathlib

/-!
Proof of `WeierstrassCurve.Affine.Rat.weakBSD.R3.H1.R2.H2.R1.H2.R1.H2`:
Modularity of a periodic weighted Gaussian theta series with harmonic polynomial `x + i y`
in `CuspForm (CongruenceSubgroup.Gamma0 (4 * m ^ 2)) 2`.

Provenance and credit:
- `OMAThetaStep` adapts the two-dimensional Jacobi theta inversion and cusp-decay construction
  from `proofs/WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R1.H1.R1.H2.R2.H2.R2.H1.R1.H3.lean`
  (by @theopavlove and @7fff-zip).
- `OMAH2Solution` (@7fff-zip) connects arbitrary `ZMod m`-periodic weights with `ZMod.χ₄`
  central character to `OMAThetaStep.cuspTh` and `hasSum_coeffTh`.
-/

namespace OMAThetaStep

open Complex Real

/- ## Stage 1: inversion formula with characteristic, from the Jacobi theta function -/

/-- The series of the Gaussians shifted by `a`. -/
lemma hasSum_P0 (a : ℂ) {w : ℂ} (hw : 0 < w.im) :
    HasSum (fun n : ℤ => cexp (π * I * ((n : ℂ) + a) ^ 2 * w))
      (cexp (π * I * a ^ 2 * w) * jacobiTheta₂ (a * w) w) := by
  have h := (hasSum_jacobiTheta₂_term (a * w) hw).mul_left (cexp (π * I * a ^ 2 * w))
  refine h.congr_fun fun n => ?_
  rw [jacobiTheta₂_term, ← Complex.exp_add]
  congr 1
  ring

/-- The series of the Gaussians shifted by `a`, with a linear factor. -/
lemma hasSum_P1 (a : ℂ) {w : ℂ} (hw : 0 < w.im) :
    HasSum (fun n : ℤ => ((n : ℂ) + a) * cexp (π * I * ((n : ℂ) + a) ^ 2 * w))
      (cexp (π * I * a ^ 2 * w) *
        (jacobiTheta₂' (a * w) w / (2 * π * I) + a * jacobiTheta₂ (a * w) w)) := by
  have h1 := (hasSum_jacobiTheta₂'_term (a * w) hw).div_const (2 * π * I)
  have h0 := (hasSum_jacobiTheta₂_term (a * w) hw).mul_left a
  have h := (h1.add h0).mul_left (cexp (π * I * a ^ 2 * w))
  refine h.congr_fun fun n => ?_
  have hpi : (2 * (π : ℂ) * I) ≠ 0 := Complex.two_pi_I_ne_zero
  rw [jacobiTheta₂'_term, jacobiTheta₂_term]
  have e : cexp (π * I * ((n : ℂ) + a) ^ 2 * w) =
      cexp (π * I * a ^ 2 * w) * cexp (2 * π * I * n * (a * w) + π * I * n ^ 2 * w) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  rw [e]
  field_simp

/-- The dual series. -/
lemma hasSum_Q0 (a : ℂ) {w : ℂ} (hw : 0 < w.im) :
    HasSum (fun k : ℤ => cexp (2 * π * I * k * a + π * I * (k : ℂ) ^ 2 * w))
      (jacobiTheta₂ a w) :=
  hasSum_jacobiTheta₂_term a hw

/-- The dual series with a linear factor. -/
lemma hasSum_Q1 (a : ℂ) {w : ℂ} (hw : 0 < w.im) :
    HasSum (fun k : ℤ => (k : ℂ) * cexp (2 * π * I * k * a + π * I * (k : ℂ) ^ 2 * w))
      (jacobiTheta₂' a w / (2 * π * I)) := by
  have h1 := (hasSum_jacobiTheta₂'_term a hw).div_const (2 * π * I)
  refine h1.congr_fun fun k => ?_
  have hpi : (2 * (π : ℂ) * I) ≠ 0 := Complex.two_pi_I_ne_zero
  rw [jacobiTheta₂'_term, jacobiTheta₂_term]
  field_simp

lemma ne_zero_of_im_pos {w : ℂ} (hw : 0 < w.im) : w ≠ 0 := by
  rintro rfl
  simp at hw

lemma im_neg_one_div_pos {w : ℂ} (hw : 0 < w.im) : 0 < (-1 / w).im := by
  rw [div_eq_mul_inv, neg_one_mul, neg_im, inv_im, neg_div, neg_neg]
  exact div_pos hw (normSq_pos.mpr (ne_zero_of_im_pos hw))

/-- Functional equation, without linear factor. -/
lemma fe_P0 (a : ℂ) {w : ℂ} (hw : 0 < w.im) :
    cexp (π * I * a ^ 2 * w) * jacobiTheta₂ (a * w) w =
      1 / (-I * w) ^ (1 / 2 : ℂ) * jacobiTheta₂ a (-1 / w) := by
  have hw0 : w ≠ 0 := ne_zero_of_im_pos hw
  rw [jacobiTheta₂_functional_equation (a * w) w]
  have e1 : a * w / w = a := by field_simp
  have e2 : -π * I * (a * w) ^ 2 / w = -(π * I * a ^ 2 * w) := by field_simp
  rw [e1, e2, Complex.exp_neg]
  have hne : cexp (π * I * a ^ 2 * w) ≠ 0 := Complex.exp_ne_zero _
  field_simp

/-- Functional equation, with linear factor. -/
lemma fe_P1 (a : ℂ) {w : ℂ} (hw : 0 < w.im) :
    cexp (π * I * a ^ 2 * w) *
        (jacobiTheta₂' (a * w) w / (2 * π * I) + a * jacobiTheta₂ (a * w) w) =
      1 / (-I * w) ^ (1 / 2 : ℂ) * (1 / w) * (jacobiTheta₂' a (-1 / w) / (2 * π * I)) := by
  have hw0 : w ≠ 0 := ne_zero_of_im_pos hw
  have hpi : (2 * (π : ℂ) * I) ≠ 0 := Complex.two_pi_I_ne_zero
  rw [jacobiTheta₂'_functional_equation (a * w) w, jacobiTheta₂_functional_equation (a * w) w]
  have e1 : a * w / w = a := by field_simp
  have e2 : -π * I * (a * w) ^ 2 / w = -(π * I * a ^ 2 * w) := by field_simp
  rw [e1, e2, Complex.exp_neg]
  have hne : cexp (π * I * a ^ 2 * w) ≠ 0 := Complex.exp_ne_zero _
  field_simp
  ring

lemma sqrt_mul_sqrt {w : ℂ} (hw : 0 < w.im) :
    (-I * w) ^ (1 / 2 : ℂ) * (-I * w) ^ (1 / 2 : ℂ) = -I * w := by
  have h : -I * w ≠ 0 := mul_ne_zero (neg_ne_zero.mpr I_ne_zero) (ne_zero_of_im_pos hw)
  rw [← Complex.cpow_add _ _ h]
  norm_num

/-- The dual side of the inversion formula. -/
lemma inversion_R (a₁ a₂ : ℂ) {w : ℂ} (hw : 0 < w.im) :
    HasSum (fun p : ℤ × ℤ => ((p.1 : ℂ) + I * (p.2 : ℂ)) *
        cexp (2 * π * I * ((p.1 : ℂ) * a₁ + (p.2 : ℂ) * a₂) +
          π * I * ((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2) * w))
      (jacobiTheta₂' a₁ w / (2 * π * I) * jacobiTheta₂ a₂ w +
          I * (jacobiTheta₂ a₁ w * (jacobiTheta₂' a₂ w / (2 * π * I)))) := by
  have q0₁ := hasSum_Q0 a₁ hw
  have q0₂ := hasSum_Q0 a₂ hw
  have q1₁ := hasSum_Q1 a₁ hw
  have q1₂ := hasSum_Q1 a₂ hw
  have n0₁ := q0₁.summable.norm
  have n0₂ := q0₂.summable.norm
  have n1₁ := q1₁.summable.norm
  have n1₂ := q1₂.summable.norm
  have s1 := summable_mul_of_summable_norm n1₁ n0₂
  have s2 := summable_mul_of_summable_norm n0₁ n1₂
  have hR1 := q1₁.mul q0₂ s1
  have hR2 := (q0₁.mul q1₂ s2).mul_left I
  have hR := hR1.add hR2
  refine hR.congr_fun fun p => ?_
  have e : cexp (2 * π * I * ((p.1 : ℂ) * a₁ + (p.2 : ℂ) * a₂) +
        π * I * ((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2) * w) =
      cexp (2 * π * I * p.1 * a₁ + π * I * (p.1 : ℂ) ^ 2 * w) *
        cexp (2 * π * I * p.2 * a₂ + π * I * (p.2 : ℂ) ^ 2 * w) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  rw [e]
  ring

/-- The direct side of the inversion formula. -/
lemma inversion_L (a₁ a₂ : ℂ) {w : ℂ} (hw : 0 < w.im) :
    HasSum (fun p : ℤ × ℤ => (((p.1 : ℂ) + a₁) + I * ((p.2 : ℂ) + a₂)) *
        cexp (π * I * (((p.1 : ℂ) + a₁) ^ 2 + ((p.2 : ℂ) + a₂) ^ 2) * w))
      (cexp (π * I * a₁ ^ 2 * w) *
            (jacobiTheta₂' (a₁ * w) w / (2 * π * I) + a₁ * jacobiTheta₂ (a₁ * w) w) *
          (cexp (π * I * a₂ ^ 2 * w) * jacobiTheta₂ (a₂ * w) w) +
        I * (cexp (π * I * a₁ ^ 2 * w) * jacobiTheta₂ (a₁ * w) w *
          (cexp (π * I * a₂ ^ 2 * w) *
            (jacobiTheta₂' (a₂ * w) w / (2 * π * I) + a₂ * jacobiTheta₂ (a₂ * w) w)))) := by
  have p0₁ := hasSum_P0 a₁ hw
  have p0₂ := hasSum_P0 a₂ hw
  have p1₁ := hasSum_P1 a₁ hw
  have p1₂ := hasSum_P1 a₂ hw
  have n0₁ := p0₁.summable.norm
  have n0₂ := p0₂.summable.norm
  have n1₁ := p1₁.summable.norm
  have n1₂ := p1₂.summable.norm
  have s1 := summable_mul_of_summable_norm n1₁ n0₂
  have s2 := summable_mul_of_summable_norm n0₁ n1₂
  have hL1 := p1₁.mul p0₂ s1
  have hL2 := (p0₁.mul p1₂ s2).mul_left I
  have hL := hL1.add hL2
  refine hL.congr_fun fun p => ?_
  have e : cexp (π * I * (((p.1 : ℂ) + a₁) ^ 2 + ((p.2 : ℂ) + a₂) ^ 2) * w) =
      cexp (π * I * ((p.1 : ℂ) + a₁) ^ 2 * w) * cexp (π * I * ((p.2 : ℂ) + a₂) ^ 2 * w) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  rw [e]
  ring

/-- The algebraic identity between the two sides. -/
lemma inversion_key (A₁ A₂ B₁ B₂ s w : ℂ) (hs : s * s = -I * w) (hw0 : w ≠ 0) :
    (1 / s * (1 / w) * B₁) * (1 / s * A₂) + I * ((1 / s * A₁) * (1 / s * (1 / w) * B₂)) =
      I / w ^ 2 * (B₁ * A₂ + I * (A₁ * B₂)) := by
  have hs0 : s ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hs
    exact (mul_ne_zero (neg_ne_zero.mpr I_ne_zero) hw0) hs.symm
  have e : 1 / s * (1 / s) = I / w := by
    rw [one_div_mul_one_div, hs,
      div_eq_div_iff (mul_ne_zero (neg_ne_zero.mpr I_ne_zero) hw0) hw0]
    linear_combination w * Complex.I_sq
  calc (1 / s * (1 / w) * B₁) * (1 / s * A₂) + I * ((1 / s * A₁) * (1 / s * (1 / w) * B₂))
      = (1 / s * (1 / s)) * (1 / w) * (B₁ * A₂ + I * (A₁ * B₂)) := by ring
    _ = I / w ^ 2 * (B₁ * A₂ + I * (A₁ * B₂)) := by
        rw [e]
        field_simp

/-- **Inversion formula with characteristic**, two-dimensional, weight one. -/
theorem inversion_char (a₁ a₂ : ℂ) {w : ℂ} (hw : 0 < w.im) :
    ∃ R : ℂ,
      HasSum (fun p : ℤ × ℤ => ((p.1 : ℂ) + I * (p.2 : ℂ)) *
        cexp (2 * π * I * ((p.1 : ℂ) * a₁ + (p.2 : ℂ) * a₂) +
          π * I * ((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2) * (-1 / w))) R ∧
      HasSum (fun p : ℤ × ℤ => (((p.1 : ℂ) + a₁) + I * ((p.2 : ℂ) + a₂)) *
        cexp (π * I * (((p.1 : ℂ) + a₁) ^ 2 + ((p.2 : ℂ) + a₂) ^ 2) * w)) (I / w ^ 2 * R) := by
  have hw' := im_neg_one_div_pos hw
  have hw0 : w ≠ 0 := ne_zero_of_im_pos hw
  refine ⟨_, inversion_R a₁ a₂ hw', ?_⟩
  have h := inversion_L a₁ a₂ hw
  rw [fe_P0 a₁ hw, fe_P0 a₂ hw, fe_P1 a₁ hw, fe_P1 a₂ hw] at h
  rw [inversion_key _ _ _ _ _ _ (sqrt_mul_sqrt hw) hw0] at h
  exact h

/- ## Stage 2: theta series with periodic weights -/

/-- `e(x) = exp(2 pi i x)`. -/
noncomputable def ee (x : ℂ) : ℂ := cexp (2 * π * I * x)

/-- The additive character `j ↦ exp (2 π i j / M)` of the integers. -/
noncomputable def eM (M : ℕ) (j : ℤ) : ℂ := cexp (2 * π * I * j / M)

/-- The term of the weight one theta series. -/
noncomputable def tt (σ : ℂ) (p : ℤ × ℤ) : ℂ :=
  ((p.1 : ℂ) + I * (p.2 : ℂ)) * ee (((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2) * σ)

/-- The weight one theta series with weights `w`. -/
noncomputable def Th (w : ℤ → ℤ → ℂ) (σ : ℂ) : ℂ := ∑' p : ℤ × ℤ, w p.1 p.2 * tt σ p

/-- The finite Fourier transform of a weight on `(ℤ/M)²`. -/
noncomputable def FT (M : ℕ) (f : ℤ → ℤ → ℂ) (k l : ℤ) : ℂ :=
  ∑ r ∈ Finset.Ico (0 : ℤ) M, ∑ s ∈ Finset.Ico (0 : ℤ) M, f r s * eM M (r * k + s * l)

/-- Weights that are periodic of period `M` in each variable. -/
def Per (M : ℕ) (f : ℤ → ℤ → ℂ) : Prop :=
  ∀ a b q : ℤ, f (a + M * q) b = f a b ∧ f a (b + M * q) = f a b

lemma ee_add (x y : ℂ) : ee (x + y) = ee x * ee y := by
  unfold ee
  rw [← Complex.exp_add]
  congr 1
  ring

lemma norm_ee (x : ℂ) : ‖ee x‖ = Real.exp (-2 * π * x.im) := by
  unfold ee
  rw [Complex.norm_exp]
  congr 1
  have e : 2 * (π : ℂ) * I * x = ((2 * π : ℝ) : ℂ) * (I * x) := by push_cast; ring
  rw [e, Complex.re_ofReal_mul]
  simp

lemma eM_add (M : ℕ) (i j : ℤ) : eM M (i + j) = eM M i * eM M j := by
  unfold eM
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma eM_mul_self {M : ℕ} (hM : 0 < M) (q : ℤ) : eM M ((M : ℤ) * q) = 1 := by
  unfold eM
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have e : 2 * (π : ℂ) * I * (((M : ℤ) * q : ℤ) : ℂ) / M = (q : ℂ) * (2 * π * I) := by
    push_cast
    field_simp
  rw [e, Complex.exp_int_mul_two_pi_mul_I]

lemma eM_add_mul {M : ℕ} (hM : 0 < M) (j q : ℤ) : eM M (j + (M : ℤ) * q) = eM M j := by
  rw [eM_add, eM_mul_self hM, mul_one]

lemma eM_scale_right {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (j : ℤ) :
    eM (m * n) ((n : ℤ) * j) = eM m j := by
  unfold eM
  have hm' : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  congr 1
  push_cast
  field_simp

lemma eM_scale_left {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (j : ℤ) :
    eM (m * n) ((m : ℤ) * j) = eM n j := by
  unfold eM
  have hm' : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  congr 1
  push_cast
  field_simp

lemma norm_eM (M : ℕ) (j : ℤ) : ‖eM M j‖ = 1 := by
  unfold eM
  have e : 2 * (π : ℂ) * I * (j : ℂ) / M = ((2 * π * j / M : ℝ) : ℂ) * I := by push_cast; ring
  rw [e, Complex.norm_exp_ofReal_mul_I]

lemma eM_eq_ee (M : ℕ) (j : ℤ) : eM M j = ee ((j : ℂ) / M) := by
  unfold eM ee
  congr 1
  ring

/-- The norm of the term of the theta series. -/
lemma norm_tt (σ : ℂ) (p : ℤ × ℤ) :
    ‖tt σ p‖ = ‖(p.1 : ℂ) + I * (p.2 : ℂ)‖ *
      Real.exp (-2 * π * (((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) * σ.im)) := by
  unfold tt
  rw [norm_mul, norm_ee]
  congr 3
  have e : ((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2) * σ = (((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 : ℝ) : ℂ) * σ := by
    push_cast
    ring
  rw [e, Complex.im_ofReal_mul]

/-- The norm of the term decreases with the imaginary part. -/
lemma norm_tt_le {σ σ' : ℂ} (h : σ.im ≤ σ'.im) (p : ℤ × ℤ) : ‖tt σ' p‖ ≤ ‖tt σ p‖ := by
  rw [norm_tt, norm_tt]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  rw [Real.exp_le_exp]
  have h1 : 0 ≤ (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 := by positivity
  have h2 := mul_le_mul_of_nonneg_left h h1
  have h3 : 0 < 2 * π := by positivity
  nlinarith

/-- One residue class: the sum over `g + M ℤ²` and its dual sum. -/
lemma class_inversion {M : ℕ} (hM : 0 < M) (g₁ g₂ : ℤ) {σ : ℂ} (hσ : 0 < σ.im) :
    ∃ R : ℂ,
      HasSum (fun k : ℤ × ℤ => eM M (g₁ * k.1 + g₂ * k.2) * tt (-1 / (4 * (M : ℂ) ^ 2 * σ)) k) R ∧
      HasSum (fun n : ℤ × ℤ => tt σ (g₁ + M * n.1, g₂ + M * n.2))
        (I / (4 * (M : ℂ) ^ 3 * σ ^ 2) * R) := by
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hσ0 : σ ≠ 0 := ne_zero_of_im_pos hσ
  have hw : 0 < (2 * (M : ℂ) ^ 2 * σ).im := by
    have e : 2 * (M : ℂ) ^ 2 * σ = ((2 * (M : ℝ) ^ 2 : ℝ) : ℂ) * σ := by push_cast; ring
    rw [e, Complex.im_ofReal_mul]
    have : (0 : ℝ) < M := by exact_mod_cast hM
    positivity
  obtain ⟨R, hR, hL⟩ := inversion_char ((g₁ : ℂ) / M) ((g₂ : ℂ) / M) hw
  refine ⟨R, hR.congr_fun fun k => ?_, ?_⟩
  · unfold tt eM ee
    rw [mul_left_comm, ← Complex.exp_add]
    congr 2
    push_cast
    field_simp
    ring
  · have h := hL.mul_left (M : ℂ)
    have e : (M : ℂ) * (I / (2 * (M : ℂ) ^ 2 * σ) ^ 2 * R) = I / (4 * (M : ℂ) ^ 3 * σ ^ 2) * R := by
      field_simp
      ring
    rw [e] at h
    refine h.congr_fun fun n => ?_
    have e1 : (M : ℂ) * ((n.1 : ℂ) + (g₁ : ℂ) / M + I * ((n.2 : ℂ) + (g₂ : ℂ) / M)) =
        ((g₁ + M * n.1 : ℤ) : ℂ) + I * ((g₂ + M * n.2 : ℤ) : ℂ) := by
      push_cast
      field_simp
      ring
    have e2 : (π : ℂ) * I * (((n.1 : ℂ) + (g₁ : ℂ) / M) ^ 2 + ((n.2 : ℂ) + (g₂ : ℂ) / M) ^ 2) *
          (2 * (M : ℂ) ^ 2 * σ) =
        2 * π * I * ((((g₁ + M * n.1 : ℤ) : ℂ) ^ 2 + ((g₂ + M * n.2 : ℤ) : ℂ) ^ 2) * σ) := by
      push_cast
      field_simp
      ring
    unfold tt ee
    simp only
    rw [← e1, ← e2]
    exact mul_assoc _ _ _

/-- The terms of the theta series are summable. -/
lemma summable_tt {σ : ℂ} (hσ : 0 < σ.im) : Summable (tt σ) := by
  obtain ⟨R, -, hL⟩ := class_inversion (M := 1) one_pos 0 0 hσ
  refine hL.summable.congr fun n => ?_
  simp

/-- A periodic weight is bounded. -/
lemma Per.bounded {M : ℕ} (hM : 0 < M) {w : ℤ → ℤ → ℂ} (hw : Per M w) :
    ∃ C : ℝ, ∀ x y : ℤ, ‖w x y‖ ≤ C := by
  have hM' : (0 : ℤ) < M := by exact_mod_cast hM
  refine ⟨∑ r ∈ Finset.Ico (0 : ℤ) M, ∑ s ∈ Finset.Ico (0 : ℤ) M, ‖w r s‖, fun x y => ?_⟩
  have e : w x y = w (x % M) (y % M) := by
    have h1 := (hw (x % M) y (x / M)).1
    have h2 := (hw (x % M) (y % M) (y / M)).2
    rw [Int.emod_add_mul_ediv] at h1 h2
    exact h1.trans h2
  rw [e]
  have hx : x % M ∈ Finset.Ico (0 : ℤ) M :=
    Finset.mem_Ico.mpr ⟨Int.emod_nonneg _ hM'.ne', Int.emod_lt_of_pos _ hM'⟩
  have hy : y % M ∈ Finset.Ico (0 : ℤ) M :=
    Finset.mem_Ico.mpr ⟨Int.emod_nonneg _ hM'.ne', Int.emod_lt_of_pos _ hM'⟩
  calc ‖w (x % M) (y % M)‖ ≤ ∑ s ∈ Finset.Ico (0 : ℤ) M, ‖w (x % M) s‖ :=
        Finset.single_le_sum (f := fun s => ‖w (x % M) s‖) (fun _ _ => norm_nonneg _) hy
    _ ≤ ∑ r ∈ Finset.Ico (0 : ℤ) M, ∑ s ∈ Finset.Ico (0 : ℤ) M, ‖w r s‖ :=
        Finset.single_le_sum (f := fun r => ∑ s ∈ Finset.Ico (0 : ℤ) M, ‖w r s‖)
          (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) hx

/-- The Fourier transform of a weight is bounded. -/
lemma FT_bounded (M : ℕ) (w : ℤ → ℤ → ℂ) : ∃ C : ℝ, ∀ k l : ℤ, ‖FT M w k l‖ ≤ C := by
  refine ⟨∑ r ∈ Finset.Ico (0 : ℤ) M, ∑ s ∈ Finset.Ico (0 : ℤ) M, ‖w r s‖, fun k l => ?_⟩
  unfold FT
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ => ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun s _ => ?_)
  rw [norm_mul, norm_eM, mul_one]

/-- The theta series of a bounded weight converges. -/
lemma summable_Th {w : ℤ → ℤ → ℂ} (hw : ∃ C : ℝ, ∀ x y : ℤ, ‖w x y‖ ≤ C) {σ : ℂ}
    (hσ : 0 < σ.im) : Summable (fun p : ℤ × ℤ => w p.1 p.2 * tt σ p) := by
  obtain ⟨C, hC⟩ := hw
  refine Summable.of_norm_bounded ((summable_tt hσ).norm.mul_left C) fun p => ?_
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hC _ _) (norm_nonneg _)

/-- The term of the theta series restricted to a residue class. -/
noncomputable def mask (M : ℕ) (g : ℤ × ℤ) (F : ℤ × ℤ → ℂ) (p : ℤ × ℤ) : ℂ :=
  if (M : ℤ) ∣ p.1 - g.1 ∧ (M : ℤ) ∣ p.2 - g.2 then F p else 0

lemma hasSum_mask {M : ℕ} (hM : 0 < M) (g : ℤ × ℤ) (F : ℤ × ℤ → ℂ) {S : ℂ}
    (h : HasSum (fun n : ℤ × ℤ => F (g.1 + M * n.1, g.2 + M * n.2)) S) :
    HasSum (mask M g F) S := by
  have hM' : (M : ℤ) ≠ 0 := by exact_mod_cast hM.ne'
  have hinj : Function.Injective (fun n : ℤ × ℤ => ((g.1 + M * n.1, g.2 + M * n.2) : ℤ × ℤ)) := by
    intro a b hab
    simp only [Prod.mk.injEq, add_right_inj] at hab
    exact Prod.ext (mul_left_cancel₀ hM' hab.1) (mul_left_cancel₀ hM' hab.2)
  refine (Function.Injective.hasSum_iff hinj ?_).mp ?_
  · intro p hp
    unfold mask
    rw [if_neg]
    rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    exact hp ⟨(a, b), Prod.ext (by simp only; linarith) (by simp only; linarith)⟩
  · refine h.congr_fun fun n => ?_
    simp [mask]

lemma sum_mask {M : ℕ} (hM : 0 < M) {w : ℤ → ℤ → ℂ} (hw : Per M w) (F : ℤ × ℤ → ℂ)
    (p : ℤ × ℤ) :
    ∑ g ∈ Finset.Ico (0 : ℤ) M ×ˢ Finset.Ico (0 : ℤ) M, w g.1 g.2 * mask M g F p =
      w p.1 p.2 * F p := by
  have hM' : (0 : ℤ) < M := by exact_mod_cast hM
  have hx : p.1 % M ∈ Finset.Ico (0 : ℤ) M :=
    Finset.mem_Ico.mpr ⟨Int.emod_nonneg _ hM'.ne', Int.emod_lt_of_pos _ hM'⟩
  have hy : p.2 % M ∈ Finset.Ico (0 : ℤ) M :=
    Finset.mem_Ico.mpr ⟨Int.emod_nonneg _ hM'.ne', Int.emod_lt_of_pos _ hM'⟩
  rw [Finset.sum_eq_single (p.1 % M, p.2 % M)]
  · have e : w (p.1 % M) (p.2 % M) = w p.1 p.2 := by
      have h1 := (hw (p.1 % M) p.2 (p.1 / M)).1
      have h2 := (hw (p.1 % M) (p.2 % M) (p.2 / M)).2
      rw [Int.emod_add_mul_ediv] at h1 h2
      exact (h1.trans h2).symm
    unfold mask
    rw [if_pos ⟨Int.dvd_self_sub_of_emod_eq rfl, Int.dvd_self_sub_of_emod_eq rfl⟩, e]
  · intro g hg hne
    unfold mask
    rw [if_neg, mul_zero]
    rintro ⟨h1, h2⟩
    rw [Finset.mem_product, Finset.mem_Ico, Finset.mem_Ico] at hg
    apply hne
    have e1 : p.1 % M = g.1 := by
      rw [Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd h1),
        Int.emod_eq_of_lt hg.1.1 hg.1.2]
    have e2 : p.2 % M = g.2 := by
      rw [Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd h2),
        Int.emod_eq_of_lt hg.2.1 hg.2.2]
    exact Prod.ext e1.symm e2.symm
  · intro h
    exact absurd (Finset.mem_product.mpr ⟨hx, hy⟩) h

/-- **The inversion formula** of the theta series of a periodic weight. -/
theorem Th_inversion {M : ℕ} (hM : 0 < M) {w : ℤ → ℤ → ℂ} (hw : Per M w) {σ : ℂ}
    (hσ : 0 < σ.im) :
    Th w σ = I / (4 * (M : ℂ) ^ 3 * σ ^ 2) * Th (FT M w) (-1 / (4 * (M : ℂ) ^ 2 * σ)) := by
  classical
  -- the dual sums of the classes
  choose R hR hL using fun g : ℤ × ℤ => class_inversion hM g.1 g.2 hσ
  -- the direct side
  have h1 : HasSum (fun p : ℤ × ℤ => w p.1 p.2 * tt σ p)
      (∑ g ∈ Finset.Ico (0 : ℤ) M ×ˢ Finset.Ico (0 : ℤ) M,
        w g.1 g.2 * (I / (4 * (M : ℂ) ^ 3 * σ ^ 2) * R g)) := by
    have h := hasSum_sum (s := Finset.Ico (0 : ℤ) M ×ˢ Finset.Ico (0 : ℤ) M)
      (f := fun (g : ℤ × ℤ) (p : ℤ × ℤ) => w g.1 g.2 * mask M g (tt σ) p)
      (a := fun g => w g.1 g.2 * (I / (4 * (M : ℂ) ^ 3 * σ ^ 2) * R g))
      (fun g _ => (hasSum_mask hM g (tt σ) (hL g)).mul_left (w g.1 g.2))
    refine h.congr_fun fun p => ?_
    exact (sum_mask hM hw (tt σ) p).symm
  -- the dual side
  have h2 : HasSum (fun k : ℤ × ℤ => FT M w k.1 k.2 * tt (-1 / (4 * (M : ℂ) ^ 2 * σ)) k)
      (∑ g ∈ Finset.Ico (0 : ℤ) M ×ˢ Finset.Ico (0 : ℤ) M, w g.1 g.2 * R g) := by
    have h := hasSum_sum (s := Finset.Ico (0 : ℤ) M ×ˢ Finset.Ico (0 : ℤ) M)
      (f := fun (g : ℤ × ℤ) (k : ℤ × ℤ) =>
        w g.1 g.2 * (eM M (g.1 * k.1 + g.2 * k.2) * tt (-1 / (4 * (M : ℂ) ^ 2 * σ)) k))
      (a := fun g => w g.1 g.2 * R g)
      (fun g _ => (hR g).mul_left (w g.1 g.2))
    refine h.congr_fun fun k => ?_
    unfold FT
    rw [Finset.sum_product, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ => ?_
    ring
  unfold Th
  rw [h1.tsum_eq, h2.tsum_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  ring

/- ## Stage 3: finite Fourier analysis on `(ℤ/M)²` -/

/-- The Chinese remainder theorem for sums: for coprime `m` and `n`, a sum over the residues modulo
`m * n` of a function of period `m * n` is the double sum over `a` modulo `m` and `c` modulo `n` of
its values at `n * a + m * c`. -/
lemma crt_sum {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (h : Nat.Coprime m n) (F : ℤ → ℂ)
    (hF : ∀ x q : ℤ, F (x + (m : ℤ) * n * q) = F x) :
    ∑ r ∈ Finset.Ico (0 : ℤ) ((m : ℤ) * n), F r =
      ∑ a ∈ Finset.Ico (0 : ℤ) m, ∑ c ∈ Finset.Ico (0 : ℤ) n, F (n * a + m * c) := by
  have hm' : (0 : ℤ) < m := by exact_mod_cast hm
  have hn' : (0 : ℤ) < n := by exact_mod_cast hn
  have hmn : (0 : ℤ) < (m : ℤ) * n := mul_pos hm' hn'
  have hcop : IsCoprime (m : ℤ) (n : ℤ) := Nat.isCoprime_iff_coprime.mpr h
  have hmod : ∀ x : ℤ, F (x % ((m : ℤ) * n)) = F x := by
    intro x
    have h1 := hF (x % ((m : ℤ) * n)) (x / ((m : ℤ) * n))
    rw [Int.emod_add_mul_ediv] at h1
    exact h1.symm
  rw [← Finset.sum_product']
  have hinj : Set.InjOn (fun p : ℤ × ℤ ↦ ((n : ℤ) * p.1 + m * p.2) % ((m : ℤ) * n))
      (Finset.Ico (0 : ℤ) m ×ˢ Finset.Ico (0 : ℤ) n : Finset (ℤ × ℤ)) := by
    rintro ⟨a, c⟩ hp ⟨a', c'⟩ hp' heq
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_Ico] at hp hp'
    simp only at heq
    have hdvd : (m : ℤ) * n ∣ ((n : ℤ) * a' + m * c') - ((n : ℤ) * a + m * c) :=
      Int.ModEq.dvd heq
    have h1 : (m : ℤ) ∣ (a' - a) := by
      have h2 : (m : ℤ) ∣ (a' - a) * n := by
        have h3 : (m : ℤ) ∣ ((n : ℤ) * a' + m * c') - ((n : ℤ) * a + m * c) :=
          (dvd_mul_right _ _).trans hdvd
        have h4 : (a' - a) * (n : ℤ) =
            ((n : ℤ) * a' + m * c') - ((n : ℤ) * a + m * c) - m * (c' - c) := by ring
        rw [h4]
        exact dvd_sub h3 (dvd_mul_right _ _)
      exact hcop.dvd_of_dvd_mul_right h2
    have h1' : (n : ℤ) ∣ (c' - c) := by
      have h2 : (n : ℤ) ∣ (c' - c) * m := by
        have h3 : (n : ℤ) ∣ ((n : ℤ) * a' + m * c') - ((n : ℤ) * a + m * c) :=
          (dvd_mul_left _ _).trans hdvd
        have h4 : (c' - c) * (m : ℤ) =
            ((n : ℤ) * a' + m * c') - ((n : ℤ) * a + m * c) - n * (a' - a) := by ring
        rw [h4]
        exact dvd_sub h3 (dvd_mul_right _ _)
      exact hcop.symm.dvd_of_dvd_mul_right h2
    have ea : a' - a = 0 := Int.eq_zero_of_abs_lt_dvd h1 (by
      rw [abs_lt]
      constructor <;> linarith [hp.1.1, hp.1.2, hp'.1.1, hp'.1.2])
    have ec : c' - c = 0 := Int.eq_zero_of_abs_lt_dvd h1' (by
      rw [abs_lt]
      constructor <;> linarith [hp.2.1, hp.2.2, hp'.2.1, hp'.2.2])
    exact Prod.ext (by simp only; linarith) (by simp only; linarith)
  have himg : (Finset.Ico (0 : ℤ) m ×ˢ Finset.Ico (0 : ℤ) n).image
      (fun p : ℤ × ℤ ↦ ((n : ℤ) * p.1 + m * p.2) % ((m : ℤ) * n)) =
        Finset.Ico (0 : ℤ) ((m : ℤ) * n) := by
    apply Finset.eq_of_subset_of_card_le
    · intro r hr
      obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hr
      exact Finset.mem_Ico.mpr ⟨Int.emod_nonneg _ hmn.ne', Int.emod_lt_of_pos _ hmn⟩
    · rw [Finset.card_image_of_injOn hinj, Finset.card_product, Int.card_Ico, Int.card_Ico,
        Int.card_Ico]
      simp
  rw [← himg, Finset.sum_image hinj]
  exact Finset.sum_congr rfl fun p _ ↦ hmod _

/-- The Fourier transform modulo `m * n` of a product of a weight of period `m` and a weight of
period `n`, for coprime `m` and `n`, is a product of Fourier transforms modulo `m` and modulo
`n`. -/
lemma FT_mul {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (h : Nat.Coprime m n) {f g : ℤ → ℤ → ℂ}
    (hf : Per m f) (hg : Per n g) (k l : ℤ) :
    FT (m * n) (fun a b ↦ f a b * g a b) k l =
      FT m (fun a b ↦ f (n * a) (n * b)) k l *
        FT n (fun a b ↦ g (m * a) (m * b)) k l := by
  have hmn : 0 < m * n := Nat.mul_pos hm hn
  have hcast : ((m * n : ℕ) : ℤ) = (m : ℤ) * n := by push_cast; ring
  unfold FT
  rw [hcast]
  -- the Chinese remainder theorem in the first variable
  rw [crt_sum hm hn h (fun r ↦ ∑ s ∈ Finset.Ico (0 : ℤ) ((m : ℤ) * n),
    f r s * g r s * eM (m * n) (r * k + s * l))]
  swap
  · intro x q
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have e1 : x + (m : ℤ) * n * q = x + m * (n * q) := by ring
    have e2 : x + (m : ℤ) * n * q = x + n * (m * q) := by ring
    have e3 : (x + (m : ℤ) * n * q) * k + s * l = (x * k + s * l) + ((m * n : ℕ) : ℤ) * (q * k) := by
      push_cast
      ring
    rw [e3, eM_add_mul hmn]
    congr 2
    · rw [e1]
      exact (hf x s (n * q)).1
    · rw [e2]
      exact (hg x s (m * q)).1
  -- the Chinese remainder theorem in the second variable
  have step : ∀ a c : ℤ, (∑ s ∈ Finset.Ico (0 : ℤ) ((m : ℤ) * n),
      f (n * a + m * c) s * g (n * a + m * c) s *
        eM (m * n) ((n * a + m * c) * k + s * l)) =
      ∑ a' ∈ Finset.Ico (0 : ℤ) m, ∑ c' ∈ Finset.Ico (0 : ℤ) n,
        (f (n * a) (n * a') * eM m (a * k + a' * l)) *
          (g (m * c) (m * c') * eM n (c * k + c' * l)) := by
    intro a c
    rw [crt_sum hm hn h (fun s ↦ f (n * a + m * c) s * g (n * a + m * c) s *
      eM (m * n) ((n * a + m * c) * k + s * l))]
    · refine Finset.sum_congr rfl fun a' _ ↦ Finset.sum_congr rfl fun c' _ ↦ ?_
      have e1 : f ((n : ℤ) * a + m * c) (n * a' + m * c') = f (n * a) (n * a') := by
        rw [(hf _ _ c).1, (hf _ _ c').2]
      have e2 : g ((n : ℤ) * a + m * c) (n * a' + m * c') = g (m * c) (m * c') := by
        have e3 : (n : ℤ) * a + m * c = m * c + n * a := by ring
        have e4 : (n : ℤ) * a' + m * c' = m * c' + n * a' := by ring
        rw [e3, e4, (hg _ _ a).1, (hg _ _ a').2]
      have e5 : ((n : ℤ) * a + m * c) * k + (n * a' + m * c') * l =
          (n : ℤ) * (a * k + a' * l) + (m : ℤ) * (c * k + c' * l) := by ring
      rw [e1, e2, e5, eM_add, eM_scale_right hm hn, eM_scale_left hm hn]
      ring
    · intro x q
      have e1 : x + (m : ℤ) * n * q = x + m * (n * q) := by ring
      have e2 : x + (m : ℤ) * n * q = x + n * (m * q) := by ring
      have e3 : ((n : ℤ) * a + m * c) * k + (x + (m : ℤ) * n * q) * l =
          (((n : ℤ) * a + m * c) * k + x * l) + ((m * n : ℕ) : ℤ) * (q * l) := by
        push_cast
        ring
      rw [e3, eM_add_mul hmn]
      congr 2
      · rw [e1]
        exact (hf _ x (n * q)).2
      · rw [e2]
        exact (hg _ x (m * q)).2
  rw [Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun c _ ↦ step a c]
  -- the sum of products is the product of the sums
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_comm, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a' _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [Finset.mul_sum]

/-- A sum over the residues `0 ≤ r < N` of a function of `r` modulo `N` is a sum over `ZMod N`. -/
lemma sum_Ico_zmod (N : ℕ) [NeZero N] (H : ZMod N → ℂ) :
    ∑ r ∈ Finset.Ico (0 : ℤ) N, H (r : ZMod N) = ∑ x : ZMod N, H x := by
  refine Finset.sum_bij' (fun r _ ↦ (r : ZMod N)) (fun x _ ↦ (x.val : ℤ))
    (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro x _
    exact Finset.mem_Ico.mpr ⟨Int.natCast_nonneg _, by exact_mod_cast ZMod.val_lt x⟩
  · intro r hr
    rw [Finset.mem_Ico] at hr
    rw [ZMod.val_intCast, Int.emod_eq_of_lt hr.1 hr.2]
  · intro x _
    simp

/-- A periodic function of the integers as a function on `ZMod d`. -/
lemma periodic_eq_zmod {d : ℕ} (hd : 0 < d) (F : ℤ → ℂ) (hF : ∀ x q : ℤ, F (x + d * q) = F x)
    (r : ℤ) : haveI : NeZero d := ⟨hd.ne'⟩
    F r = F (((r : ZMod d).val : ℕ) : ℤ) := by
  have : NeZero d := ⟨hd.ne'⟩
  rw [ZMod.val_intCast]
  have h := hF (r % d) (r / d)
  rw [Int.emod_add_mul_ediv] at h
  exact h

/-- A sum of a periodic function over a full system of residues is invariant under shifts. -/
lemma sum_Ico_shift {d : ℕ} (hd : 0 < d) (F : ℤ → ℂ) (hF : ∀ x q : ℤ, F (x + d * q) = F x)
    (s : ℤ) : ∑ r ∈ Finset.Ico (0 : ℤ) d, F (r + s) = ∑ r ∈ Finset.Ico (0 : ℤ) d, F r := by
  have : NeZero d := ⟨hd.ne'⟩
  calc ∑ r ∈ Finset.Ico (0 : ℤ) d, F (r + s)
      = ∑ r ∈ Finset.Ico (0 : ℤ) d,
          (fun x : ZMod d => F (((x + (s : ZMod d)).val : ℕ) : ℤ)) (r : ZMod d) := by
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [periodic_eq_zmod hd F hF (r + s)]
        push_cast
        rfl
    _ = ∑ x : ZMod d, F (((x + (s : ZMod d)).val : ℕ) : ℤ) :=
        sum_Ico_zmod d (fun x : ZMod d => F (((x + (s : ZMod d)).val : ℕ) : ℤ))
    _ = ∑ x : ZMod d, F ((x.val : ℕ) : ℤ) :=
        Equiv.sum_comp (Equiv.addRight (s : ZMod d)) (fun x : ZMod d => F ((x.val : ℕ) : ℤ))
    _ = ∑ r ∈ Finset.Ico (0 : ℤ) d, (fun x : ZMod d => F ((x.val : ℕ) : ℤ)) (r : ZMod d) :=
        (sum_Ico_zmod d (fun x : ZMod d => F ((x.val : ℕ) : ℤ))).symm
    _ = ∑ r ∈ Finset.Ico (0 : ℤ) d, F r :=
        Finset.sum_congr rfl fun r _ => (periodic_eq_zmod hd F hF r).symm

/-- The quadratic Gauss sum modulo `d` with multiplier `k`. -/
noncomputable def GS (d : ℕ) (k : ℤ) : ℂ := ∑ r ∈ Finset.Ico (0 : ℤ) d, eM d (k * r ^ 2)

/-- Completing the square in a quadratic Gauss sum with a linear term. -/
lemma quad_shift {d : ℕ} (hd : 0 < d) (k c u : ℤ) (h : (d : ℤ) ∣ 4 * k * c + 1) :
    ∑ r ∈ Finset.Ico (0 : ℤ) d, eM d (k * r ^ 2 + r * u) = eM d (c * u ^ 2) * GS d k := by
  obtain ⟨t, ht⟩ := h
  have hterm : ∀ r : ℤ, eM d (k * r ^ 2 + r * u) =
      eM d (c * u ^ 2) * eM d (k * (r + (-(2 * c * u))) ^ 2) := by
    intro r
    have e : k * r ^ 2 + r * u =
        (c * u ^ 2 + k * (r + (-(2 * c * u))) ^ 2) + (d : ℤ) * (t * (r * u - c * u ^ 2)) := by
      linear_combination (r * u - c * u ^ 2) * ht
    rw [e, eM_add_mul hd, eM_add]
  rw [Finset.sum_congr rfl fun r _ => hterm r, ← Finset.mul_sum]
  congr 1
  refine sum_Ico_shift hd (fun r => eM d (k * r ^ 2)) (fun x q => ?_) _
  have e : k * (x + (d : ℤ) * q) ^ 2 = k * x ^ 2 + (d : ℤ) * (k * (2 * x * q + d * q ^ 2)) := by
    ring
  show eM d (k * (x + (d : ℤ) * q) ^ 2) = eM d (k * x ^ 2)
  rw [e, eM_add_mul hd]

/-- The Fourier transform of a Gaussian weight. -/
lemma FT_gauss {d : ℕ} (hd : 0 < d) (k c : ℤ) (h : (d : ℤ) ∣ 4 * k * c + 1) (u v : ℤ) :
    FT d (fun x y => eM d (k * (x ^ 2 + y ^ 2))) u v =
      eM d (c * (u ^ 2 + v ^ 2)) * GS d k ^ 2 := by
  unfold FT
  have hterm : ∀ r s : ℤ, eM d (k * (r ^ 2 + s ^ 2)) * eM d (r * u + s * v) =
      eM d (k * r ^ 2 + r * u) * eM d (k * s ^ 2 + s * v) := by
    intro r s
    rw [← eM_add, ← eM_add]
    congr 1
    ring
  rw [Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => hterm r s,
    ← Finset.sum_mul_sum, quad_shift hd k c u h, quad_shift hd k c v h]
  have e : c * (u ^ 2 + v ^ 2) = c * u ^ 2 + c * v ^ 2 := by ring
  rw [e, eM_add]
  ring

/-- The Fourier transform of the weight twisted by a Gaussian of coprime modulus. -/
lemma FT_twist {m d : ℕ} (hm : 0 < m) (hd : 0 < d) (hcop : Nat.Coprime m d) {φ : ℤ → ℤ → ℂ}
    (hφ : Per m φ) (ε : ℂ) (hε : ∀ x y : ℤ, φ (d * x) (d * y) = ε * φ x y) (hε2 : ε * ε = 1)
    (b c : ℤ) (h : (d : ℤ) ∣ 4 * (b * (m : ℤ) ^ 2) * c + 1)
    (hG : GS d (b * (m : ℤ) ^ 2) ^ 2 = ε * d) (u v : ℤ) :
    FT (m * d) (fun x y => φ x y * eM d (b * (x ^ 2 + y ^ 2))) u v *
        eM d (-(c * (u ^ 2 + v ^ 2))) = d * FT m φ u v := by
  have hper : Per d (fun x y => eM d (b * (x ^ 2 + y ^ 2))) := by
    intro x y q
    constructor
    · have e : b * ((x + (d : ℤ) * q) ^ 2 + y ^ 2) =
          b * (x ^ 2 + y ^ 2) + (d : ℤ) * (b * (2 * x * q + d * q ^ 2)) := by ring
      simp only
      rw [e, eM_add_mul hd]
    · have e : b * (x ^ 2 + (y + (d : ℤ) * q) ^ 2) =
          b * (x ^ 2 + y ^ 2) + (d : ℤ) * (b * (2 * y * q + d * q ^ 2)) := by ring
      simp only
      rw [e, eM_add_mul hd]
  rw [FT_mul hm hd hcop hφ hper]
  have e1 : FT m (fun a b => φ (d * a) (d * b)) u v = ε * FT m φ u v := by
    unfold FT
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    show φ (d * r) (d * s) * eM m (r * u + s * v) = ε * (φ r s * eM m (r * u + s * v))
    rw [hε]
    ring
  have e2 : (fun a b' : ℤ => eM d (b * (((m : ℤ) * a) ^ 2 + ((m : ℤ) * b') ^ 2))) =
      fun x y => eM d (b * (m : ℤ) ^ 2 * (x ^ 2 + y ^ 2)) := by
    funext x y
    congr 1
    ring
  rw [e1, e2, FT_gauss hd _ c h, hG]
  have e3 : eM d (c * (u ^ 2 + v ^ 2)) * eM d (-(c * (u ^ 2 + v ^ 2))) = 1 := by
    rw [← eM_add, add_neg_cancel]
    simp [eM]
  linear_combination (d : ℂ) * FT m φ u v * ε * ε * e3 + (d : ℂ) * FT m φ u v * hε2

/- ## Stage 4: the quadratic Gauss sum modulo an odd number -/

/-- The sign `(-1 | d)` of an odd `d`. -/
noncomputable def eps (d : ℤ) : ℂ := if d % 4 = 1 then 1 else -1

lemma eps_mul {a b : ℤ} (ha : Odd a) (hb : Odd b) : eps (a * b) = eps a * eps b := by
  have ha' : a % 4 = 1 ∨ a % 4 = 3 := by
    obtain ⟨j, rfl⟩ := ha
    omega
  have hb' : b % 4 = 1 ∨ b % 4 = 3 := by
    obtain ⟨j, rfl⟩ := hb
    omega
  unfold eps
  rw [Int.mul_emod]
  rcases ha' with h | h <;> rcases hb' with h' | h' <;> rw [h, h'] <;> norm_num

lemma eps_mul_self (d : ℤ) : eps d * eps d = 1 := by
  unfold eps
  split_ifs <;> norm_num

/-- The Gauss sum is multiplicative in the modulus. -/
lemma GS_mul {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (h : Nat.Coprime a b) (k : ℤ) :
    GS (a * b) k = GS a (k * b) * GS b (k * a) := by
  have hab : 0 < a * b := Nat.mul_pos ha hb
  have hcast : ((a * b : ℕ) : ℤ) = (a : ℤ) * b := by push_cast; ring
  unfold GS
  rw [hcast, crt_sum ha hb h (fun r => eM (a * b) (k * r ^ 2)), Finset.sum_mul_sum]
  · refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    have e : k * ((b : ℤ) * x + a * y) ^ 2 =
        (b : ℤ) * (k * b * x ^ 2) + (a : ℤ) * (k * a * y ^ 2) +
          ((a * b : ℕ) : ℤ) * (2 * k * x * y) := by
      push_cast
      ring
    rw [e, eM_add_mul hab, eM_add, eM_scale_right ha hb, eM_scale_left ha hb]
  · intro x q
    have e : k * (x + (a : ℤ) * b * q) ^ 2 =
        k * x ^ 2 + ((a * b : ℕ) : ℤ) * (k * (2 * x * q + a * b * q ^ 2)) := by
      push_cast
      ring
    show eM (a * b) (k * (x + (a : ℤ) * b * q) ^ 2) = eM (a * b) (k * x ^ 2)
    rw [e, eM_add_mul hab]

/-- The sum of an additive character over a full system of residues. -/
lemma sum_eM_mul {p : ℕ} (hp : 0 < p) (j : ℤ) :
    ∑ t ∈ Finset.Ico (0 : ℤ) p, eM p (j * t) = if (p : ℤ) ∣ j then (p : ℂ) else 0 := by
  classical
  have : NeZero p := ⟨hp.ne'⟩
  calc ∑ t ∈ Finset.Ico (0 : ℤ) p, eM p (j * t)
      = ∑ t ∈ Finset.Ico (0 : ℤ) p,
          (fun x : ZMod p => (ZMod.stdAddChar (x * (j : ZMod p)) : ℂ)) (t : ZMod p) := by
        refine Finset.sum_congr rfl fun t _ => ?_
        show eM p (j * t) = ZMod.stdAddChar ((t : ZMod p) * (j : ZMod p))
        rw [← Int.cast_mul, ZMod.stdAddChar_coe]
        unfold eM
        congr 2
        push_cast
        ring
    _ = ∑ x : ZMod p, (ZMod.stdAddChar (x * (j : ZMod p)) : ℂ) :=
        sum_Ico_zmod p (fun x : ZMod p => (ZMod.stdAddChar (x * (j : ZMod p)) : ℂ))
    _ = ((if (j : ZMod p) = 0 then Fintype.card (ZMod p) else 0 : ℕ) : ℂ) :=
        AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar p)
    _ = if (p : ℤ) ∣ j then (p : ℂ) else 0 := by
        rw [ZMod.card]
        simp only [ZMod.intCast_zmod_eq_zero_iff_dvd]
        split_ifs <;> simp

/-- Splitting the residues modulo `A * B` as `x + A * t`. -/
lemma sum_Ico_mul (A B : ℕ) (hA : 0 < A) (F : ℤ → ℂ) :
    ∑ r ∈ Finset.Ico (0 : ℤ) ((A : ℤ) * B), F r =
      ∑ x ∈ Finset.Ico (0 : ℤ) A, ∑ t ∈ Finset.Ico (0 : ℤ) B, F (x + A * t) := by
  have hA' : (0 : ℤ) < A := by exact_mod_cast hA
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_nbij' (fun p : ℤ × ℤ => p.1 + A * p.2) (fun r : ℤ => (r % A, r / A))
    ?_ ?_ ?_ ?_ ?_
  · intro p hp
    rw [Finset.mem_product, Finset.mem_Ico, Finset.mem_Ico] at hp
    rw [Finset.mem_Ico]
    constructor
    · nlinarith [hp.1.1, hp.2.1]
    · nlinarith [hp.1.2, hp.2.2]
  · intro r hr
    rw [Finset.mem_Ico] at hr
    rw [Finset.mem_product, Finset.mem_Ico, Finset.mem_Ico]
    refine ⟨⟨Int.emod_nonneg _ hA'.ne', Int.emod_lt_of_pos _ hA'⟩,
      Int.ediv_nonneg hr.1 hA'.le, ?_⟩
    exact Int.ediv_lt_of_lt_mul hA' (by linarith [hr.2, mul_comm (A : ℤ) (B : ℤ)])
  · intro p hp
    rw [Finset.mem_product, Finset.mem_Ico, Finset.mem_Ico] at hp
    refine Prod.ext ?_ ?_
    · show (p.1 + A * p.2) % A = p.1
      rw [Int.add_mul_emod_self_left, Int.emod_eq_of_lt hp.1.1 hp.1.2]
    · show (p.1 + A * p.2) / A = p.2
      rw [Int.add_mul_ediv_left _ _ hA'.ne', Int.ediv_eq_zero_of_lt hp.1.1 hp.1.2, zero_add]
  · intro r _
    exact Int.emod_add_mul_ediv r A
  · intro p _
    rfl

/-- A sum over the multiples of `p` among the residues modulo `p * B`. -/
lemma sum_Ico_multiples (p B : ℕ) (hp : 0 < p) (H : ℤ → ℂ) :
    ∑ x ∈ Finset.Ico (0 : ℤ) ((p : ℤ) * B), (if (p : ℤ) ∣ x then H x else 0) =
      ∑ y ∈ Finset.Ico (0 : ℤ) B, H (p * y) := by
  have hp' : (0 : ℤ) < p := by exact_mod_cast hp
  rw [sum_Ico_mul p B hp, Finset.sum_eq_single 0]
  · refine Finset.sum_congr rfl fun y _ => ?_
    rw [zero_add, if_pos (dvd_mul_right _ _)]
  · intro x hx hx0
    refine Finset.sum_eq_zero fun y _ => ?_
    rw [if_neg]
    intro hdiv
    have h1 : (p : ℤ) ∣ x := (Int.dvd_add_left (dvd_mul_right _ _)).mp hdiv
    rw [Finset.mem_Ico] at hx
    exact hx0 (Int.eq_zero_of_dvd_of_nonneg_of_lt hx.1 hx.2 h1)
  · intro h
    exact absurd (Finset.mem_Ico.mpr ⟨le_rfl, hp'⟩) h

/-- Reduction of the Gauss sum modulo `p ^ (n + 2)` to the Gauss sum modulo `p ^ n`. -/
lemma GS_pow_succ_succ {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (n : ℕ) (k : ℤ)
    (hk : ¬ (p : ℤ) ∣ k) : GS (p ^ (n + 2)) k = p * GS (p ^ n) k := by
  have hp0 : 0 < p := hp.pos
  have hA : 0 < p ^ (n + 1) := pow_pos hp0 _
  have hpn : 0 < p ^ n := pow_pos hp0 _
  have hd : 0 < p ^ (n + 2) := pow_pos hp0 _
  have hpp : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hiff : ∀ x : ℤ, (p : ℤ) ∣ 2 * k * x ↔ (p : ℤ) ∣ x := by
    intro x
    constructor
    · intro h
      rcases hpp.dvd_or_dvd h with h1 | h1
      · rcases hpp.dvd_or_dvd h1 with h2 | h2
        · exfalso
          have h3 : p ∣ 2 := by exact_mod_cast h2
          exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h3)
        · exact absurd h2 hk
      · exact h1
    · intro h
      exact Dvd.dvd.mul_left h _
  have hinner : ∀ x : ℤ, ∑ t ∈ Finset.Ico (0 : ℤ) p,
      eM (p ^ (n + 2)) (k * (x + ((p ^ (n + 1) : ℕ) : ℤ) * t) ^ 2) =
        if (p : ℤ) ∣ x then (p : ℂ) * eM (p ^ (n + 2)) (k * x ^ 2) else 0 := by
    intro x
    have hterm : ∀ t : ℤ, eM (p ^ (n + 2)) (k * (x + ((p ^ (n + 1) : ℕ) : ℤ) * t) ^ 2) =
        eM (p ^ (n + 2)) (k * x ^ 2) * eM p (2 * k * x * t) := by
      intro t
      have e : k * (x + ((p ^ (n + 1) : ℕ) : ℤ) * t) ^ 2 =
          (k * x ^ 2 + ((p ^ (n + 1) : ℕ) : ℤ) * (2 * k * x * t)) +
            ((p ^ (n + 2) : ℕ) : ℤ) * (k * p ^ n * t ^ 2) := by
        push_cast
        ring
      rw [e, eM_add_mul hd, eM_add]
      congr 1
      have e2 : eM (p ^ (n + 2)) (((p ^ (n + 1) : ℕ) : ℤ) * (2 * k * x * t)) =
          eM (p ^ (n + 1) * p) (((p ^ (n + 1) : ℕ) : ℤ) * (2 * k * x * t)) := by
        congr 1
      rw [e2, eM_scale_left hA hp0]
    rw [Finset.sum_congr rfl fun t _ => hterm t, ← Finset.mul_sum, sum_eM_mul hp0]
    simp only [hiff]
    split_ifs <;> ring
  have hcast : ((p ^ (n + 2) : ℕ) : ℤ) = ((p ^ (n + 1) : ℕ) : ℤ) * (p : ℕ) := by
    push_cast
    ring
  have hcast2 : ((p ^ (n + 1) : ℕ) : ℤ) = (p : ℤ) * ((p ^ n : ℕ) : ℤ) := by
    push_cast
    ring
  calc GS (p ^ (n + 2)) k
      = ∑ r ∈ Finset.Ico (0 : ℤ) (((p ^ (n + 1) : ℕ) : ℤ) * (p : ℕ)),
          eM (p ^ (n + 2)) (k * r ^ 2) := by
        unfold GS
        rw [hcast]
    _ = ∑ x ∈ Finset.Ico (0 : ℤ) ((p ^ (n + 1) : ℕ) : ℤ), ∑ t ∈ Finset.Ico (0 : ℤ) (p : ℕ),
          eM (p ^ (n + 2)) (k * (x + ((p ^ (n + 1) : ℕ) : ℤ) * t) ^ 2) :=
        sum_Ico_mul (p ^ (n + 1)) p hA (fun r => eM (p ^ (n + 2)) (k * r ^ 2))
    _ = ∑ x ∈ Finset.Ico (0 : ℤ) ((p : ℤ) * ((p ^ n : ℕ) : ℤ)),
          (if (p : ℤ) ∣ x then (fun x : ℤ => (p : ℂ) * eM (p ^ (n + 2)) (k * x ^ 2)) x else 0) := by
        have hset : Finset.Ico (0 : ℤ) ((p : ℤ) * ((p ^ n : ℕ) : ℤ)) =
            Finset.Ico (0 : ℤ) ((p ^ (n + 1) : ℕ) : ℤ) := by rw [hcast2]
        rw [hset]
        exact Finset.sum_congr rfl fun x _ => hinner x
    _ = ∑ y ∈ Finset.Ico (0 : ℤ) ((p ^ n : ℕ) : ℤ),
          (fun x : ℤ => (p : ℂ) * eM (p ^ (n + 2)) (k * x ^ 2)) ((p : ℤ) * y) :=
        sum_Ico_multiples p (p ^ n) hp0 (fun x : ℤ => (p : ℂ) * eM (p ^ (n + 2)) (k * x ^ 2))
    _ = p * GS (p ^ n) k := by
        unfold GS
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        show (p : ℂ) * eM (p ^ (n + 2)) (k * ((p : ℤ) * y) ^ 2) = p * eM (p ^ n) (k * y ^ 2)
        congr 1
        have e : k * ((p : ℤ) * y) ^ 2 = ((p ^ 2 : ℕ) : ℤ) * (k * y ^ 2) := by
          push_cast
          ring
        have e2 : eM (p ^ (n + 2)) (((p ^ 2 : ℕ) : ℤ) * (k * y ^ 2)) =
            eM (p ^ 2 * p ^ n) (((p ^ 2 : ℕ) : ℤ) * (k * y ^ 2)) := by
          congr 1
          ring
        rw [e, e2, eM_scale_left (pow_pos hp0 2) hpn]

section Prime

variable {p : ℕ} [Fact p.Prime]

/-- The quadratic character of `ZMod p`, with complex values. -/
noncomputable def chiP (p : ℕ) [Fact p.Prime] : MulChar (ZMod p) ℂ :=
  (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)

lemma chiP_quad : (chiP p).IsQuadratic :=
  (quadraticChar_isQuadratic (ZMod p)).comp _

lemma ringChar_ne_two (hp2 : p ≠ 2) : ringChar (ZMod p) ≠ 2 := by
  rw [ZMod.ringChar_zmod_n]
  exact hp2

lemma chiP_ne_one (hp2 : p ≠ 2) : chiP p ≠ 1 :=
  (MulChar.ringHomComp_ne_one_iff (RingHom.injective_int (Int.castRingHom ℂ))).mpr
    (quadraticChar_ne_one (ringChar_ne_two hp2))

lemma chiP_zero : chiP p 0 = 0 := MulChar.map_zero _

lemma chiP_sq {x : ZMod p} (hx : x ≠ 0) : chiP p x * chiP p x = 1 := by
  rw [← map_mul, ← pow_two]
  unfold chiP
  rw [MulChar.ringHomComp_apply, quadraticChar_sq_one' hx]
  simp

/-- The Gauss sum of the quadratic character. -/
noncomputable def GP (p : ℕ) [Fact p.Prime] : ℂ := gaussSum (chiP p) ZMod.stdAddChar

lemma GP_sq (hp2 : p ≠ 2) : GP p ^ 2 = chiP p (-1) * p := by
  have h := gaussSum_sq (chiP_ne_one hp2) chiP_quad (ZMod.isPrimitive_stdAddChar p)
  rw [ZMod.card] at h
  exact h

/-- The expansion of the quadratic character in additive characters. -/
lemma chiP_mul_GP (hp2 : p ≠ 2) (x : ZMod p) :
    ∑ t : ZMod p, chiP p t * ZMod.stdAddChar (t * x) = chiP p x * GP p := by
  by_cases hx : x = 0
  · subst hx
    simp only [mul_zero, AddChar.map_zero_eq_one, mul_one, chiP_zero, zero_mul]
    exact MulChar.sum_eq_zero_of_ne_one (chiP_ne_one hp2)
  · have h := gaussSum_mulShift (chiP p) ZMod.stdAddChar (Units.mk0 x hx)
    rw [Units.val_mk0] at h
    have h2 : gaussSum (chiP p) (AddChar.mulShift ZMod.stdAddChar x) =
        ∑ t : ZMod p, chiP p t * ZMod.stdAddChar (t * x) := by
      unfold gaussSum
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [AddChar.mulShift_apply, mul_comm x t]
    rw [← h2, GP, ← h, ← mul_assoc, chiP_sq hx, one_mul]

/-- The quadratic Gauss sum `∑ ψ (t a²)`. -/
lemma sum_sq (hp2 : p ≠ 2) {t : ZMod p} (ht : t ≠ 0) :
    ∑ a : ZMod p, (ZMod.stdAddChar (t * a ^ 2) : ℂ) = chiP p t * GP p := by
  classical
  have h1 : ∑ a : ZMod p, (ZMod.stdAddChar (t * a ^ 2) : ℂ) =
      ∑ x : ZMod p, ∑ a ∈ Finset.univ.filter (fun a : ZMod p ↦ a ^ 2 = x),
        (ZMod.stdAddChar (t * a ^ 2) : ℂ) :=
    (Finset.sum_fiberwise Finset.univ (fun a : ZMod p ↦ a ^ 2)
      (fun a ↦ (ZMod.stdAddChar (t * a ^ 2) : ℂ))).symm
  have h2 : ∀ x : ZMod p, ∑ a ∈ Finset.univ.filter (fun a : ZMod p ↦ a ^ 2 = x),
      (ZMod.stdAddChar (t * a ^ 2) : ℂ) =
        chiP p x * ZMod.stdAddChar (x * t) + ZMod.stdAddChar (x * t) := by
    intro x
    have h3 : ∀ a ∈ Finset.univ.filter (fun a : ZMod p ↦ a ^ 2 = x),
        (ZMod.stdAddChar (t * a ^ 2) : ℂ) = ZMod.stdAddChar (x * t) := by
      intro a ha
      rw [(Finset.mem_filter.mp ha).2, mul_comm]
    rw [Finset.sum_congr rfl h3, Finset.sum_const, nsmul_eq_mul]
    have h4 := quadraticChar_card_sqrts (ringChar_ne_two hp2) x
    have h5 : ({a : ZMod p | a ^ 2 = x}.toFinset) =
        Finset.univ.filter (fun a : ZMod p ↦ a ^ 2 = x) := by
      ext a
      simp
    rw [h5] at h4
    have h6 : (((Finset.univ.filter (fun a : ZMod p ↦ a ^ 2 = x)).card : ℕ) : ℂ) =
        chiP p x + 1 := by
      unfold chiP
      rw [MulChar.ringHomComp_apply]
      have h7 := congrArg (Int.cast : ℤ → ℂ) h4
      push_cast at h7
      rw [h7]
      simp
    rw [h6]
    ring
  rw [h1, Finset.sum_congr rfl fun x _ ↦ h2 x, Finset.sum_add_distrib, chiP_mul_GP hp2 t,
    AddChar.sum_mulShift t (ZMod.isPrimitive_stdAddChar p), if_neg ht, Nat.cast_zero, add_zero]

/-- The square of the Gauss sum modulo an odd prime. -/
lemma GS_prime_sq (hp2 : p ≠ 2) (k : ℤ) (hk : ¬ (p : ℤ) ∣ k) :
    GS p k ^ 2 = eps (p : ℤ) * (p : ℂ) := by
  have hk0 : (k : ZMod p) ≠ 0 := by
    rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have e : GS p k = chiP p (k : ZMod p) * GP p := by
    rw [← sum_sq hp2 hk0,
      ← sum_Ico_zmod p (fun a : ZMod p => (ZMod.stdAddChar ((k : ZMod p) * a ^ 2) : ℂ))]
    unfold GS
    refine Finset.sum_congr rfl fun r _ => ?_
    show eM p (k * r ^ 2) = ZMod.stdAddChar ((k : ZMod p) * (r : ZMod p) ^ 2)
    rw [← Int.cast_pow, ← Int.cast_mul, ZMod.stdAddChar_coe]
    rfl
  have hodd : p % 2 = 1 := (Fact.out : p.Prime).eq_two_or_odd.resolve_left hp2
  have e2 : chiP p (-1) = eps (p : ℤ) := by
    unfold chiP eps
    rw [MulChar.ringHomComp_apply, quadraticChar_neg_one (ringChar_ne_two hp2), ZMod.card,
      ZMod.χ₄_nat_eq_if_mod_four, if_neg (by omega)]
    have h4 : ((p : ℤ) % 4 = 1) ↔ (p % 4 = 1) := by omega
    simp only [h4]
    split_ifs <;> simp
  rw [e, mul_pow, GP_sq hp2, pow_two, chiP_sq hk0, one_mul, e2]

end Prime

/-- The square of the Gauss sum modulo a power of an odd prime. -/
lemma GS_prime_pow {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (n : ℕ) (k : ℤ) (hk : ¬ (p : ℤ) ∣ k) :
    GS (p ^ n) k ^ 2 = eps ((p ^ n : ℕ) : ℤ) * ((p ^ n : ℕ) : ℂ) := by
  have hodd : Odd (p : ℤ) := by
    have h := hp.eq_two_or_odd.resolve_left hp2
    exact ⟨(p / 2 : ℕ), by omega⟩
  induction n using Nat.twoStepInduction with
  | zero =>
    have e : Finset.Ico (0 : ℤ) ((1 : ℕ) : ℤ) = {0} := by decide
    unfold GS
    rw [pow_zero, e]
    simp [eps, eM]
  | one =>
    have : Fact p.Prime := ⟨hp⟩
    rw [pow_one]
    exact GS_prime_sq hp2 k hk
  | more n ih0 _ =>
    rw [GS_pow_succ_succ hp hp2 n k hk, mul_pow, ih0]
    have he : eps ((p ^ (n + 2) : ℕ) : ℤ) = eps ((p ^ n : ℕ) : ℤ) := by
      have e : ((p ^ (n + 2) : ℕ) : ℤ) = ((p ^ n : ℕ) : ℤ) * ((p : ℤ) * (p : ℤ)) := by
        push_cast
        ring
      have ho : Odd (((p ^ n : ℕ) : ℤ)) := by
        push_cast
        exact hodd.pow
      rw [e, eps_mul ho (hodd.mul hodd), eps_mul hodd hodd, eps_mul_self, mul_one]
    rw [he]
    push_cast
    ring

/-- **The quadratic Gauss sum**: for odd `d` and `k` prime to `d`, the square of
`∑ e(k r² / d)` is `(-1 | d) d`. -/
theorem GS_sq (d : ℕ) (hodd : Odd d) :
    ∀ k : ℤ, IsCoprime k (d : ℤ) → GS d k ^ 2 = eps (d : ℤ) * (d : ℂ) := by
  induction d using Nat.recOnPosPrimePosCoprime with
  | prime_pow p n hp hn =>
    intro k hk
    have hp2 : p ≠ 2 := by
      rintro rfl
      exact (Nat.not_even_iff_odd.mpr hodd) ((Nat.even_pow.mpr ⟨even_two, hn.ne'⟩))
    have hpk : ¬ (p : ℤ) ∣ k := by
      intro h
      have h1 : (p : ℤ) ∣ ((p ^ n : ℕ) : ℤ) := by
        push_cast
        exact dvd_pow_self _ hn.ne'
      have h2 : IsUnit (p : ℤ) := hk.isUnit_of_dvd' h h1
      rw [Int.ofNat_isUnit, Nat.isUnit_iff] at h2
      exact hp.one_lt.ne' h2
    exact GS_prime_pow hp hp2 n k hpk
  | zero => exact absurd hodd (by decide)
  | one =>
    intro k _
    have e : Finset.Ico (0 : ℤ) ((1 : ℕ) : ℤ) = {0} := by decide
    unfold GS
    rw [e]
    simp [eps, eM]
  | coprime a b ha hb hab iha ihb =>
    intro k hk
    have hoa : Odd a := (Nat.odd_mul.mp hodd).1
    have hob : Odd b := (Nat.odd_mul.mp hodd).2
    have hk' : IsCoprime k ((a : ℤ) * (b : ℤ)) := by
      have e : ((a * b : ℕ) : ℤ) = (a : ℤ) * b := by push_cast; ring
      rwa [e] at hk
    have hcab : IsCoprime (a : ℤ) (b : ℤ) := Nat.isCoprime_iff_coprime.mpr hab
    have h1 : IsCoprime (k * b) (a : ℤ) := (hk'.of_mul_right_left).mul_left hcab.symm
    have h2 : IsCoprime (k * a) (b : ℤ) := (hk'.of_mul_right_right).mul_left hcab
    have hoa' : Odd (a : ℤ) := by exact_mod_cast hoa
    have hob' : Odd (b : ℤ) := by exact_mod_cast hob
    rw [GS_mul (by omega) (by omega) hab, mul_pow, iha hoa (k * b) h1, ihb hob (k * a) h2]
    push_cast
    rw [eps_mul hoa' hob']
    ring

/- ## Stage 5: transformation of the theta series under the modular group -/

/-- A weight of period `m` has period `m * n`. -/
lemma Per.mul_right {m : ℕ} {w : ℤ → ℤ → ℂ} (hw : Per m w) (n : ℕ) : Per (m * n) w := by
  intro a b q
  have e : ((m * n : ℕ) : ℤ) * q = (m : ℤ) * (n * q) := by push_cast; ring
  rw [e]
  exact hw a b (n * q)

/-- The weight twisted by a Gaussian of modulus `n` has period `m * n`. -/
lemma Per.twist {m : ℕ} {w : ℤ → ℤ → ℂ} (hw : Per m w) {n : ℕ} (hn : 0 < n) (b : ℤ) :
    Per (m * n) (fun x y => w x y * eM n (b * (x ^ 2 + y ^ 2))) := by
  intro x y q
  have h := hw.mul_right n x y q
  constructor
  · have e : b * ((x + ((m * n : ℕ) : ℤ) * q) ^ 2 + y ^ 2) =
        b * (x ^ 2 + y ^ 2) + (n : ℤ) * (b * m * q * (2 * x + m * n * q)) := by
      push_cast
      ring
    show w (x + ((m * n : ℕ) : ℤ) * q) y * eM n (b * ((x + ((m * n : ℕ) : ℤ) * q) ^ 2 + y ^ 2)) =
      w x y * eM n (b * (x ^ 2 + y ^ 2))
    rw [h.1, e, eM_add_mul hn]
  · have e : b * (x ^ 2 + (y + ((m * n : ℕ) : ℤ) * q) ^ 2) =
        b * (x ^ 2 + y ^ 2) + (n : ℤ) * (b * m * q * (2 * y + m * n * q)) := by
      push_cast
      ring
    show w x (y + ((m * n : ℕ) : ℤ) * q) * eM n (b * (x ^ 2 + (y + ((m * n : ℕ) : ℤ) * q) ^ 2)) =
      w x y * eM n (b * (x ^ 2 + y ^ 2))
    rw [h.2, e, eM_add_mul hn]

/-- Translating the argument by a rational number twists the terms by a Gaussian. -/
lemma tt_add_rat {n : ℕ} (b : ℤ) (σ τ' : ℂ) (h : τ' = (b : ℂ) / n + σ) (p : ℤ × ℤ) :
    tt τ' p = eM n (b * (p.1 ^ 2 + p.2 ^ 2)) * tt σ p := by
  unfold tt
  rw [eM_eq_ee, mul_left_comm, ← ee_add, h]
  congr 2
  push_cast
  ring

/-- Translating the argument by a rational number twists the weight by a Gaussian. -/
lemma Th_add_rat {n : ℕ} (w : ℤ → ℤ → ℂ) (b : ℤ) (σ τ' : ℂ) (h : τ' = (b : ℂ) / n + σ) :
    Th w τ' = Th (fun x y => w x y * eM n (b * (x ^ 2 + y ^ 2))) σ := by
  unfold Th
  refine tsum_congr fun p => ?_
  rw [tt_add_rat b σ τ' h p]
  ring

/-- The theta series of a bounded weight decays exponentially at infinity. -/
lemma Th_decay {W : ℤ → ℤ → ℂ} {C : ℝ} (hC : ∀ x y : ℤ, ‖W x y‖ ≤ C) {τ : ℂ}
    (hτ : 1 ≤ τ.im) :
    ‖Th W τ‖ ≤ C * (∑' p : ℤ × ℤ, ‖tt I p‖) * Real.exp (-2 * π * (τ.im - 1)) := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 0)
  have hI : (0 : ℝ) < (I : ℂ).im := by simp
  have hs : HasSum (fun p : ℤ × ℤ => C * ‖tt I p‖ * Real.exp (-2 * π * (τ.im - 1)))
      (C * (∑' p : ℤ × ℤ, ‖tt I p‖) * Real.exp (-2 * π * (τ.im - 1))) :=
    (((summable_tt hI).norm.hasSum).mul_left C).mul_right _
  refine tsum_of_norm_bounded hs fun p => ?_
  rw [norm_mul, mul_assoc]
  refine mul_le_mul (hC _ _) ?_ (norm_nonneg _) hC0
  rw [norm_tt, norm_tt]
  by_cases hp : p.1 = 0 ∧ p.2 = 0
  · rw [hp.1, hp.2]
    simp
  · rw [mul_assoc ‖(p.1 : ℂ) + I * (p.2 : ℂ)‖, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg ((p.1 : ℂ) + I * (p.2 : ℂ)))
    rw [Real.exp_le_exp]
    have h1 : (1 : ℤ) ≤ p.1 ^ 2 + p.2 ^ 2 := by
      have h2 : 0 < p.1 ^ 2 + p.2 ^ 2 := by
        rcases not_and_or.mp hp with h | h
        · have := sq_pos_iff.mpr h
          have := sq_nonneg p.2
          linarith
        · have := sq_pos_iff.mpr h
          have := sq_nonneg p.1
          linarith
      linarith
    have h1' : (1 : ℝ) ≤ (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 := by exact_mod_cast h1
    simp only [I_im]
    have h3 : 0 < 2 * π := by positivity
    have h4 : 0 ≤ ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 - 1) * (τ.im - 1) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith

/-- **Invariance of the theta series** under `Γ₀(4 m²)`: the transformation under a matrix
`[[a, b], [4 m² c, d]]` of determinant one with `d > 0`. -/
theorem Th_transform {m : ℕ} (hm : 0 < m) {φ : ℤ → ℤ → ℂ} (hφ : Per m φ)
    (hε : ∀ d : ℤ, IsCoprime d (m : ℤ) → ∀ x y : ℤ, φ (d * x) (d * y) = eps d * φ x y)
    (a b c d : ℤ) (hdet : a * d - b * (4 * (m : ℤ) ^ 2 * c) = 1) (hd : 0 < d) {τ τ' : ℂ}
    (hτ : 0 < τ.im) (hτ' : 0 < τ'.im)
    (h : τ' * ((4 * (m : ℂ) ^ 2 * c) * τ + d) = a * τ + b) :
    Th φ τ' = ((4 * (m : ℂ) ^ 2 * c) * τ + d) ^ 2 * Th φ τ := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, d = (n : ℤ) := ⟨d.toNat, (Int.toNat_of_nonneg hd.le).symm⟩
  have hn : 0 < n := by exact_mod_cast hd
  have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hτ0 : τ ≠ 0 := ne_zero_of_im_pos hτ
  have hdetC : (a : ℂ) * n - b * (4 * (m : ℂ) ^ 2 * c) = 1 := by
    have h1 := congrArg (Int.cast : ℤ → ℂ) hdet
    push_cast at h1
    exact h1
  obtain ⟨D, hD⟩ : ∃ D : ℂ, D = (4 * (m : ℂ) ^ 2 * c) * τ + ((n : ℤ) : ℂ) := ⟨_, rfl⟩
  rw [← hD] at h ⊢
  rw [Int.cast_natCast] at hD
  have hD0 : D ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at h
    have h1 : (a : ℂ) * D - (4 * (m : ℂ) ^ 2 * c) * (a * τ + b) = 1 := by
      rw [hD]
      linear_combination hdetC
    rw [h0, ← h] at h1
    simp at h1
  obtain ⟨σ, hσdef⟩ : ∃ σ : ℂ, σ = τ' - (b : ℂ) / n := ⟨_, rfl⟩
  have hσim : 0 < σ.im := by
    have e : (b : ℂ) / n = (((b : ℝ) / n : ℝ) : ℂ) := by push_cast; rfl
    rw [hσdef, Complex.sub_im, e, Complex.ofReal_im, sub_zero]
    exact hτ'
  have hσ : σ * (n * D) = τ := by
    have h1 : (τ' - (b : ℂ) / n) * (n * D) = (τ' * D) * n - b * D := by
      field_simp
    rw [hσdef, h1, h, hD]
    linear_combination τ * hdetC
  have hσ0 : σ ≠ 0 := ne_zero_of_im_pos hσim
  -- arithmetic
  have hcopZ : IsCoprime (n : ℤ) (m : ℤ) := ⟨a, -(4 * m * b * c), by linear_combination hdet⟩
  have hcop : Nat.Coprime m n := Nat.isCoprime_iff_coprime.mp hcopZ.symm
  have hodd : Odd n := by
    have h1 : Odd (a * (n : ℤ)) := ⟨2 * (b * (m : ℤ) ^ 2 * c), by linear_combination hdet⟩
    have h2 : Odd (n : ℤ) := (Int.odd_mul.mp h1).2
    exact_mod_cast h2
  have hk : IsCoprime (b * (m : ℤ) ^ 2) (n : ℤ) := ⟨-(4 * c), a, by linear_combination hdet⟩
  have hdvd : (n : ℤ) ∣ 4 * (b * (m : ℤ) ^ 2) * c + 1 := ⟨a, by linear_combination -hdet⟩
  have hG := GS_sq n hodd (b * (m : ℤ) ^ 2) hk
  have hεn : ∀ x y : ℤ, φ ((n : ℤ) * x) ((n : ℤ) * y) = eps (n : ℤ) * φ x y := hε n hcopZ
  -- the four steps
  have s1 : Th φ τ' = Th (fun x y => φ x y * eM n (b * (x ^ 2 + y ^ 2))) σ :=
    Th_add_rat φ b σ τ' (by rw [hσdef]; ring)
  have s2 := Th_inversion (Nat.mul_pos hm hn) (hφ.twist hn b) hσim
  have e1 : -1 / (4 * ((m * n : ℕ) : ℂ) ^ 2 * σ) =
      ((-c : ℤ) : ℂ) / n + -1 / (4 * (m : ℂ) ^ 2 * τ) := by
    have hσ' : σ = τ / (n * D) := by
      rw [eq_div_iff (mul_ne_zero hnC hD0)]
      exact hσ
    rw [hσ']
    push_cast
    field_simp
    rw [hD]
    ring
  have s3 : Th (FT (m * n) (fun x y => φ x y * eM n (b * (x ^ 2 + y ^ 2))))
      (-1 / (4 * ((m * n : ℕ) : ℂ) ^ 2 * σ)) =
        n * Th (FT m φ) (-1 / (4 * (m : ℂ) ^ 2 * τ)) := by
    unfold Th
    rw [← tsum_mul_left]
    refine tsum_congr fun p => ?_
    rw [tt_add_rat (-c) _ _ e1 p]
    have h1 := FT_twist hm hn hcop hφ (eps (n : ℤ)) hεn (eps_mul_self _) b c hdvd hG p.1 p.2
    rw [neg_mul]
    linear_combination tt (-1 / (4 * (m : ℂ) ^ 2 * τ)) p * h1
  have s4 := Th_inversion hm hφ hτ
  rw [s1, s2, s3, s4]
  have hτ2 : τ ^ 2 = σ ^ 2 * (n * D) ^ 2 := by
    rw [← hσ]
    ring
  rw [hτ2]
  push_cast
  field_simp

/-- **Decay at the cusps**: the theta series transformed by a matrix `[[a, b], [c, d]]` of
determinant one with `c > 0` decays exponentially. -/
theorem Th_cusp_pos {m : ℕ} (hm : 0 < m) {φ : ℤ → ℤ → ℂ} (hφ : Per m φ) (a b c d : ℤ)
    (hdet : a * d - b * c = 1) (hc : 0 < c) :
    ∃ K : ℝ, ∀ τ τ' : ℂ, 4 * (m : ℝ) ^ 2 ≤ τ.im → 0 < τ'.im →
      τ' * ((c : ℂ) * τ + d) = a * τ + b →
      ‖Th φ τ'‖ ≤ K * ‖(c : ℂ) * τ + d‖ ^ 2 *
        Real.exp (-2 * π * (τ.im / (4 * (m : ℝ) ^ 2) - 1)) := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, c = (n : ℤ) := ⟨c.toNat, (Int.toNat_of_nonneg hc.le).symm⟩
  have hn : 0 < n := by exact_mod_cast hc
  obtain ⟨C, hC⟩ := FT_bounded (m * n) (fun x y => φ x y * eM n (a * (x ^ 2 + y ^ 2)))
  refine ⟨1 / (4 * (m : ℝ) ^ 3 * n) * (C * ∑' p : ℤ × ℤ, ‖tt I p‖), fun τ τ' hτ hτ' h => ?_⟩
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hdetC : (a : ℂ) * d - b * n = 1 := by
    have h1 := congrArg (Int.cast : ℤ → ℂ) hdet
    push_cast at h1
    exact h1
  obtain ⟨D, hD⟩ : ∃ D : ℂ, D = (((n : ℤ) : ℂ)) * τ + d := ⟨_, rfl⟩
  rw [← hD] at h ⊢
  rw [Int.cast_natCast] at hD
  have hD0 : D ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at h
    have h1 : (a : ℂ) * D - n * (a * τ + b) = 1 := by
      rw [hD]
      linear_combination hdetC
    rw [h0, ← h] at h1
    simp at h1
  obtain ⟨σ, hσdef⟩ : ∃ σ : ℂ, σ = τ' - (a : ℂ) / n := ⟨_, rfl⟩
  have hσim : 0 < σ.im := by
    have e : (a : ℂ) / n = (((a : ℝ) / n : ℝ) : ℂ) := by push_cast; rfl
    rw [hσdef, Complex.sub_im, e, Complex.ofReal_im, sub_zero]
    exact hτ'
  have hσ : σ * (n * D) = -1 := by
    have h1 : (τ' - (a : ℂ) / n) * (n * D) = (τ' * D) * n - a * D := by
      field_simp
    rw [hσdef, h1, h, hD]
    linear_combination -hdetC
  have hσ' : σ = -1 / (n * D) := by
    rw [eq_div_iff (mul_ne_zero hnC hD0)]
    exact hσ
  have s1 : Th φ τ' = Th (fun x y => φ x y * eM n (a * (x ^ 2 + y ^ 2))) σ :=
    Th_add_rat φ a σ τ' (by rw [hσdef]; ring)
  have s2 := Th_inversion (Nat.mul_pos hm hn) (hφ.twist hn a) hσim
  have e1 : -1 / (4 * ((m * n : ℕ) : ℂ) ^ 2 * σ) = D / (4 * (m : ℂ) ^ 2 * n) := by
    rw [hσ']
    push_cast
    field_simp
  have him : (D / (4 * (m : ℂ) ^ 2 * n)).im = τ.im / (4 * (m : ℝ) ^ 2) := by
    have e : D / (4 * (m : ℂ) ^ 2 * n) =
        ((1 / (4 * (m : ℝ) ^ 2) : ℝ) : ℂ) * τ + (((d : ℝ) / (4 * (m : ℝ) ^ 2 * n) : ℝ) : ℂ) := by
      rw [hD]
      push_cast
      field_simp
    rw [e, Complex.add_im, Complex.im_ofReal_mul, Complex.ofReal_im, add_zero]
    ring
  have hge : 1 ≤ (D / (4 * (m : ℂ) ^ 2 * n)).im := by
    rw [him, le_div_iff₀ (by positivity)]
    linarith
  have s3 := Th_decay hC hge
  have e2 : ‖I / (4 * ((m * n : ℕ) : ℂ) ^ 3 * σ ^ 2)‖ = 1 / (4 * (m : ℝ) ^ 3 * n) * ‖D‖ ^ 2 := by
    have h1 : I / (4 * ((m * n : ℕ) : ℂ) ^ 3 * σ ^ 2) = I * D ^ 2 / (4 * (m : ℂ) ^ 3 * n) := by
      rw [hσ']
      push_cast
      field_simp
    rw [h1, norm_div, norm_mul, Complex.norm_I, one_mul, norm_pow, norm_mul, norm_mul, norm_pow,
      Complex.norm_natCast, Complex.norm_natCast]
    simp only [Complex.norm_ofNat]
    ring
  rw [s1, s2, e1, norm_mul, e2, him] at *
  calc 1 / (4 * (m : ℝ) ^ 3 * n) * ‖D‖ ^ 2 *
        ‖Th (FT (m * n) fun x y => φ x y * eM n (a * (x ^ 2 + y ^ 2))) (D / (4 * (m : ℂ) ^ 2 * n))‖
      ≤ 1 / (4 * (m : ℝ) ^ 3 * n) * ‖D‖ ^ 2 * (C * (∑' p : ℤ × ℤ, ‖tt I p‖) *
          Real.exp (-2 * π * (τ.im / (4 * (m : ℝ) ^ 2) - 1))) :=
        mul_le_mul_of_nonneg_left s3 (by positivity)
    _ = 1 / (4 * (m : ℝ) ^ 3 * n) * (C * ∑' p : ℤ × ℤ, ‖tt I p‖) * ‖D‖ ^ 2 *
          Real.exp (-2 * π * (τ.im / (4 * (m : ℝ) ^ 2) - 1)) := by ring

/-- **Decay at the cusps**, for a matrix with `c ≠ 0`. -/
theorem Th_cusp {m : ℕ} (hm : 0 < m) {φ : ℤ → ℤ → ℂ} (hφ : Per m φ) (a b c d : ℤ)
    (hdet : a * d - b * c = 1) (hc : c ≠ 0) :
    ∃ K : ℝ, ∀ τ τ' : ℂ, 4 * (m : ℝ) ^ 2 ≤ τ.im → 0 < τ'.im →
      τ' * ((c : ℂ) * τ + d) = a * τ + b →
      ‖Th φ τ'‖ ≤ K * ‖(c : ℂ) * τ + d‖ ^ 2 *
        Real.exp (-2 * π * (τ.im / (4 * (m : ℝ) ^ 2) - 1)) := by
  rcases lt_or_gt_of_ne hc with hneg | hpos
  · obtain ⟨K, hK⟩ := Th_cusp_pos hm hφ (-a) (-b) (-c) (-d)
      (by rw [neg_mul_neg, neg_mul_neg]; exact hdet) (by linarith)
    refine ⟨K, fun τ τ' hτ hτ' h => ?_⟩
    have h' : τ' * (((-c : ℤ) : ℂ) * τ + ((-d : ℤ) : ℂ)) =
        ((-a : ℤ) : ℂ) * τ + ((-b : ℤ) : ℂ) := by
      push_cast
      linear_combination -h
    have h1 := hK τ τ' hτ hτ' h'
    have e : ‖((-c : ℤ) : ℂ) * τ + ((-d : ℤ) : ℂ)‖ = ‖(c : ℂ) * τ + d‖ := by
      rw [← norm_neg ((c : ℂ) * τ + d)]
      congr 1
      push_cast
      ring
    rwa [e] at h1
  · exact Th_cusp_pos hm hφ a b c d hdet hpos

/- ## Stage 6: the cusp form -/

open UpperHalfPlane hiding I
open ModularForm
open scoped MatrixGroups Manifold

/-- The theta series as a function on the upper half plane. -/
noncomputable def fTh (φ : ℤ → ℤ → ℂ) (τ : ℍ) : ℂ := 1 / 4 * Th φ (τ : ℂ)

/-- The theta series of a bounded weight is holomorphic on the upper half plane. -/
lemma differentiableOn_Th {φ : ℤ → ℤ → ℂ} (hb : ∃ C : ℝ, ∀ x y : ℤ, ‖φ x y‖ ≤ C) :
    DifferentiableOn ℂ (Th φ) {z : ℂ | 0 < z.im} := by
  obtain ⟨C, hC⟩ := hb
  intro z hz
  have hz' : 0 < z.im := hz
  have hT : 0 < z.im / 2 := by positivity
  have hU : IsOpen {w : ℂ | z.im / 2 < w.im} := isOpen_lt continuous_const Complex.continuous_im
  have hzU : z ∈ {w : ℂ | z.im / 2 < w.im} := by
    show z.im / 2 < z.im
    linarith
  have hIim : (I * ((z.im / 2 : ℝ) : ℂ)).im = z.im / 2 := by simp
  have hI : 0 < (I * ((z.im / 2 : ℝ) : ℂ)).im := by rw [hIim]; exact hT
  have hdiff : DifferentiableOn ℂ (fun w : ℂ => ∑' p : ℤ × ℤ, φ p.1 p.2 * tt w p)
      {w : ℂ | z.im / 2 < w.im} := by
    refine Complex.differentiableOn_tsum_of_summable_norm
      (u := fun p : ℤ × ℤ => C * ‖tt (I * ((z.im / 2 : ℝ) : ℂ)) p‖)
      ((summable_tt hI).norm.mul_left C) (fun p => ?_) hU (fun p w hw => ?_)
    · unfold tt ee
      fun_prop
    · rw [norm_mul]
      refine mul_le_mul (hC _ _) (norm_tt_le ?_ p) (norm_nonneg _)
        ((norm_nonneg _).trans (hC 0 0))
      rw [hIim]
      exact le_of_lt hw
  exact (hdiff.differentiableAt (hU.mem_nhds hzU)).differentiableWithinAt

/-- The theta series of a bounded weight is holomorphic. -/
lemma mdiff_fTh {φ : ℤ → ℤ → ℂ} (hb : ∃ C : ℝ, ∀ x y : ℤ, ‖φ x y‖ ≤ C) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fTh φ) := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  have h : DifferentiableOn ℂ (fun z : ℂ => 1 / 4 * Th φ z) {z : ℂ | 0 < z.im} :=
    (differentiableOn_Th hb).const_mul _
  refine h.congr fun z hz => ?_
  have hz' : 0 < z.im := hz
  simp only [Function.comp_apply, fTh]
  rw [UpperHalfPlane.ofComplex_apply_of_im_pos hz']

/-- A function on the upper half plane bounded by a decaying exponential of the imaginary part
vanishes at infinity. -/
lemma isZero_of_exp_bound (g : ℍ → ℂ) (K A κ κ₀ : ℝ) (hκ : 0 < κ)
    (h : ∀ z : ℍ, A ≤ z.im → ‖g z‖ ≤ K * Real.exp (-κ * z.im + κ₀)) : IsZeroAtImInfty g := by
  rw [UpperHalfPlane.isZeroAtImInfty_iff]
  intro ε hε
  have hK : 0 < |K| + 1 := by positivity
  refine ⟨max A ((κ₀ - Real.log (ε / (|K| + 1))) / κ), fun z hz => ?_⟩
  have h1 := h z ((le_max_left _ _).trans hz)
  have h2 : (κ₀ - Real.log (ε / (|K| + 1))) / κ ≤ z.im := (le_max_right _ _).trans hz
  have h3 : -κ * z.im + κ₀ ≤ Real.log (ε / (|K| + 1)) := by
    rw [div_le_iff₀ hκ] at h2
    linarith
  have h4 : Real.exp (-κ * z.im + κ₀) ≤ ε / (|K| + 1) := by
    calc Real.exp (-κ * z.im + κ₀) ≤ Real.exp (Real.log (ε / (|K| + 1))) :=
          Real.exp_le_exp.mpr h3
      _ = ε / (|K| + 1) := Real.exp_log (by positivity)
  calc ‖g z‖ ≤ K * Real.exp (-κ * z.im + κ₀) := h1
    _ ≤ (|K| + 1) * Real.exp (-κ * z.im + κ₀) := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
        linarith [le_abs_self K]
    _ ≤ (|K| + 1) * (ε / (|K| + 1)) := mul_le_mul_of_nonneg_left h4 hK.le
    _ = ε := by field_simp

/-- The theta series of a bounded weight vanishes at infinity. -/
lemma fTh_zero {φ : ℤ → ℤ → ℂ} (hb : ∃ C : ℝ, ∀ x y : ℤ, ‖φ x y‖ ≤ C) :
    IsZeroAtImInfty (fTh φ) := by
  obtain ⟨C, hC⟩ := hb
  refine isZero_of_exp_bound (fTh φ) (1 / 4 * (C * ∑' p : ℤ × ℤ, ‖tt I p‖)) 1 (2 * π) (2 * π)
    (by positivity) fun z hz => ?_
  have h := Th_decay hC (τ := (z : ℂ)) hz
  have e : ‖(1 / 4 : ℂ)‖ = 1 / 4 := by norm_num
  have e2 : -(2 * π) * z.im + 2 * π = -2 * π * ((z : ℂ).im - 1) := by
    rw [UpperHalfPlane.coe_im]
    ring
  unfold fTh
  rw [norm_mul, e, e2]
  calc 1 / 4 * ‖Th φ (z : ℂ)‖
      ≤ 1 / 4 * (C * (∑' p : ℤ × ℤ, ‖tt I p‖) * Real.exp (-2 * π * ((z : ℂ).im - 1))) :=
        mul_le_mul_of_nonneg_left h (by norm_num)
    _ = 1 / 4 * (C * ∑' p : ℤ × ℤ, ‖tt I p‖) * Real.exp (-2 * π * ((z : ℂ).im - 1)) := by ring

lemma det_SL2 (γ : SL(2, ℤ)) : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
  have h1 := γ.det_coe
  rw [Matrix.det_fin_two] at h1
  exact h1

lemma smul_rel (γ : SL(2, ℤ)) (z : ℍ) :
    ((γ • z : ℍ) : ℂ) * (((γ 1 0 : ℤ) : ℂ) * z + ((γ 1 1 : ℤ) : ℂ)) =
      ((γ 0 0 : ℤ) : ℂ) * z + ((γ 0 1 : ℤ) : ℂ) := by
  have hden : ((γ 1 0 : ℤ) : ℂ) * z + ((γ 1 1 : ℤ) : ℂ) ≠ 0 := by
    have h1 := UpperHalfPlane.denom_ne_zero (γ : GL (Fin 2) ℝ) z
    simpa [denom] using h1
  have e : ((γ • z : ℍ) : ℂ) = (((γ 0 0 : ℤ) : ℂ) * z + ((γ 0 1 : ℤ) : ℂ)) /
      (((γ 1 0 : ℤ) : ℂ) * z + ((γ 1 1 : ℤ) : ℂ)) := by
    rw [UpperHalfPlane.coe_specialLinearGroup_apply]
    simp
  rw [e, div_mul_cancel₀ _ hden]

lemma slash_fTh_apply (φ : ℤ → ℤ → ℂ) (γ : SL(2, ℤ)) (z : ℍ) :
    ((fTh φ) ∣[(2 : ℤ)] γ) z = 1 / 4 * Th φ ((γ • z : ℍ) : ℂ) *
      (((γ 1 0 : ℤ) : ℂ) * z + ((γ 1 1 : ℤ) : ℂ)) ^ (-2 : ℤ) := by
  rw [ModularForm.SL_slash_apply]
  simp [denom, fTh]

/-- The theta series vanishes at all cusps. -/
lemma fTh_slash_zero {m : ℕ} (hm : 0 < m) {φ : ℤ → ℤ → ℂ} (hφ : Per m φ) (γ : SL(2, ℤ)) :
    IsZeroAtImInfty ((fTh φ) ∣[(2 : ℤ)] γ) := by
  by_cases hc : γ 1 0 = 0
  · rw [ModularForm.SL_slash]
    refine UpperHalfPlane.IsZeroAtImInfty.slash 2 ?_ (fTh_zero (hφ.bounded hm))
    simp [hc]
  · obtain ⟨K, hK⟩ := Th_cusp hm hφ (γ 0 0) (γ 0 1) (γ 1 0) (γ 1 1) (det_SL2 γ) hc
    have hmR : (0 : ℝ) < m := by exact_mod_cast hm
    refine isZero_of_exp_bound _ (1 / 4 * K) (4 * (m : ℝ) ^ 2) (2 * π / (4 * (m : ℝ) ^ 2))
      (2 * π) (by positivity) fun z hz => ?_
    have hden : ((γ 1 0 : ℤ) : ℂ) * z + ((γ 1 1 : ℤ) : ℂ) ≠ 0 := by
      have h1 := UpperHalfPlane.denom_ne_zero (γ : GL (Fin 2) ℝ) z
      simpa [denom] using h1
    have hpos : 0 < ‖((γ 1 0 : ℤ) : ℂ) * z + ((γ 1 1 : ℤ) : ℂ)‖ := norm_pos_iff.mpr hden
    have h1 := hK (z : ℂ) ((γ • z : ℍ) : ℂ) hz (γ • z).im_pos (smul_rel γ z)
    have e : ‖(1 / 4 : ℂ)‖ = 1 / 4 := by norm_num
    have e2 : -(2 * π / (4 * (m : ℝ) ^ 2)) * z.im + 2 * π =
        -2 * π * ((z : ℂ).im / (4 * (m : ℝ) ^ 2) - 1) := by
      rw [UpperHalfPlane.coe_im]
      ring
    rw [slash_fTh_apply, norm_mul, norm_mul, e, norm_zpow, zpow_neg, e2]
    have e3 : ‖((γ 1 0 : ℤ) : ℂ) * z + ((γ 1 1 : ℤ) : ℂ)‖ ^ (2 : ℤ) =
        ‖((γ 1 0 : ℤ) : ℂ) * z + ((γ 1 1 : ℤ) : ℂ)‖ ^ 2 := by norm_cast
    rw [e3]
    calc 1 / 4 * ‖Th φ ((γ • z : ℍ) : ℂ)‖ * (‖((γ 1 0 : ℤ) : ℂ) * z + ((γ 1 1 : ℤ) : ℂ)‖ ^ 2)⁻¹
        ≤ 1 / 4 * (K * ‖((γ 1 0 : ℤ) : ℂ) * z + ((γ 1 1 : ℤ) : ℂ)‖ ^ 2 *
            Real.exp (-2 * π * ((z : ℂ).im / (4 * (m : ℝ) ^ 2) - 1))) *
            (‖((γ 1 0 : ℤ) : ℂ) * z + ((γ 1 1 : ℤ) : ℂ)‖ ^ 2)⁻¹ := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact mul_le_mul_of_nonneg_left h1 (by norm_num)
      _ = 1 / 4 * K * Real.exp (-2 * π * ((z : ℂ).im / (4 * (m : ℝ) ^ 2) - 1)) := by
          field_simp

/-- The theta series is invariant under `Γ₀(4 m²)` in weight two. -/
lemma fTh_slash {m : ℕ} (hm : 0 < m) {φ : ℤ → ℤ → ℂ} (hφ : Per m φ)
    (hε : ∀ d : ℤ, IsCoprime d (m : ℤ) → ∀ x y : ℤ, φ (d * x) (d * y) = eps d * φ x y)
    (γ : SL(2, ℤ)) (hγ : γ ∈ CongruenceSubgroup.Gamma0 (4 * m ^ 2)) :
    (fTh φ) ∣[(2 : ℤ)] γ = fTh φ := by
  funext z
  have hdet := det_SL2 γ
  obtain ⟨c, hc⟩ : ((4 * m ^ 2 : ℕ) : ℤ) ∣ γ 1 0 := by
    rw [CongruenceSubgroup.Gamma0_mem] at hγ
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hγ
  have hc' : γ 1 0 = 4 * (m : ℤ) ^ 2 * c := by
    rw [hc]
    push_cast
    ring
  have hden : ((γ 1 0 : ℤ) : ℂ) * z + ((γ 1 1 : ℤ) : ℂ) ≠ 0 := by
    have h1 := UpperHalfPlane.denom_ne_zero (γ : GL (Fin 2) ℝ) z
    simpa [denom] using h1
  have hrel := smul_rel γ z
  have hcC : ((γ 1 0 : ℤ) : ℂ) = 4 * (m : ℂ) ^ 2 * c := by
    rw [hc']
    push_cast
    ring
  have key : Th φ ((γ • z : ℍ) : ℂ) =
      (((γ 1 0 : ℤ) : ℂ) * z + ((γ 1 1 : ℤ) : ℂ)) ^ 2 * Th φ (z : ℂ) := by
    rcases lt_trichotomy (γ 1 1) 0 with hd | hd | hd
    · have h1 := Th_transform hm hφ hε (-(γ 0 0)) (-(γ 0 1)) (-c) (-(γ 1 1))
        (by linear_combination hdet + γ 0 1 * hc') (by linarith) z.im_pos (γ • z).im_pos
        (by
          rw [hcC] at hrel
          push_cast
          linear_combination -hrel)
      rw [h1, hcC]
      push_cast
      ring
    · exfalso
      rw [hd, hc'] at hdet
      have h4 : (4 : ℤ) ∣ 1 := ⟨-(γ 0 1 * (m : ℤ) ^ 2 * c), by linear_combination -hdet⟩
      exact absurd h4 (by decide)
    · have h1 := Th_transform hm hφ hε (γ 0 0) (γ 0 1) c (γ 1 1)
        (by linear_combination hdet + γ 0 1 * hc') hd z.im_pos (γ • z).im_pos
        (by
          rw [hcC] at hrel
          exact hrel)
      rw [h1, hcC]
  rw [slash_fTh_apply, key]
  unfold fTh
  have e : (((γ 1 0 : ℤ) : ℂ) * z + ((γ 1 1 : ℤ) : ℂ)) ^ (-2 : ℤ) =
      ((((γ 1 0 : ℤ) : ℂ) * z + ((γ 1 1 : ℤ) : ℂ)) ^ 2)⁻¹ := by
    rw [zpow_neg]
    norm_cast
  rw [e]
  field_simp

/-- The cusp form of weight two and level `Γ₀(4 m²)` attached to the weight `φ`. -/
noncomputable def cuspTh {m : ℕ} (hm : 0 < m) {φ : ℤ → ℤ → ℂ} (hφ : Per m φ)
    (hε : ∀ d : ℤ, IsCoprime d (m : ℤ) → ∀ x y : ℤ, φ (d * x) (d * y) = eps d * φ x y) :
    CuspForm ((CongruenceSubgroup.Gamma0 (4 * m ^ 2)).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2
    where
  toFun := fTh φ
  slash_action_eq' := by
    rintro _ ⟨γ, hγ, rfl⟩
    exact fTh_slash hm hφ hε γ hγ
  holo' := mdiff_fTh (hφ.bounded hm)
  zero_at_cusps' := by
    intro c hc
    have : NeZero (4 * m ^ 2) := ⟨by positivity⟩
    have hc' := (Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z _).mp hc
    rw [OnePoint.isZeroAt_iff_forall_SL2Z hc']
    intro γ _
    exact fTh_slash_zero hm hφ γ

/-- The coefficients of the theta series. -/
noncomputable def coeffTh (φ : ℤ → ℤ → ℂ) (n : ℕ) : ℂ :=
  (∑' p : ℤ × ℤ, if p.1 ^ 2 + p.2 ^ 2 = (n : ℤ) then
    φ p.1 p.2 * ((p.1 : ℂ) + I * (p.2 : ℂ)) else 0) / 4

/-- The expansion of the theta series in powers of `exp (2 π i τ)`. -/
lemma hasSum_coeffTh {φ : ℤ → ℤ → ℂ} (hb : ∃ C : ℝ, ∀ x y : ℤ, ‖φ x y‖ ≤ C) (τ : ℍ) :
    HasSum (fun n : ℕ => coeffTh φ n • Function.Periodic.qParam 1 (τ : ℂ) ^ n) (fTh φ τ) := by
  classical
  have h0 : HasSum (fun p : ℤ × ℤ => φ p.1 p.2 * tt (τ : ℂ) p) (Th φ τ) :=
    (summable_Th hb τ.im_pos).hasSum
  have h1 := h0.tsum_fiberwise (fun p : ℤ × ℤ => (p.1 ^ 2 + p.2 ^ 2).toNat)
  have h2 := h1.mul_left (1 / 4 : ℂ)
  refine h2.congr_fun fun n => ?_
  rw [tsum_subtype ((fun p : ℤ × ℤ => (p.1 ^ 2 + p.2 ^ 2).toNat) ⁻¹' {n})
    (fun p : ℤ × ℤ => φ p.1 p.2 * tt (τ : ℂ) p)]
  have key : ∀ p : ℤ × ℤ,
      (((fun p : ℤ × ℤ => (p.1 ^ 2 + p.2 ^ 2).toNat) ⁻¹' {n}).indicator
        (fun p : ℤ × ℤ => φ p.1 p.2 * tt (τ : ℂ) p)) p =
      (if p.1 ^ 2 + p.2 ^ 2 = (n : ℤ) then φ p.1 p.2 * ((p.1 : ℂ) + I * (p.2 : ℂ)) else 0) *
        Function.Periodic.qParam 1 (τ : ℂ) ^ n := by
    intro p
    have hnn : 0 ≤ p.1 ^ 2 + p.2 ^ 2 := by positivity
    by_cases h : p.1 ^ 2 + p.2 ^ 2 = (n : ℤ)
    · have hmem : p ∈ (fun p : ℤ × ℤ => (p.1 ^ 2 + p.2 ^ 2).toNat) ⁻¹' {n} := by
        show (p.1 ^ 2 + p.2 ^ 2).toNat = n
        rw [h, Int.toNat_natCast]
      rw [Set.indicator_of_mem hmem, if_pos h]
      have e : tt (τ : ℂ) p = ((p.1 : ℂ) + I * (p.2 : ℂ)) *
          Function.Periodic.qParam 1 (τ : ℂ) ^ n := by
        unfold tt ee Function.Periodic.qParam
        rw [← Complex.exp_nat_mul]
        congr 2
        have h3 : (p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2 = (n : ℂ) := by exact_mod_cast h
        rw [h3]
        simp
        ring
      rw [e]
      ring
    · have hmem : p ∉ (fun p : ℤ × ℤ => (p.1 ^ 2 + p.2 ^ 2).toNat) ⁻¹' {n} := by
        intro hp
        apply h
        have h3 : (p.1 ^ 2 + p.2 ^ 2).toNat = n := hp
        rw [← h3, Int.toNat_of_nonneg hnn]
      rw [Set.indicator_of_notMem hmem, if_neg h, zero_mul]
  rw [tsum_congr key, tsum_mul_right]
  unfold coeffTh
  rw [smul_eq_mul]
  ring

/-- Gaussian integers as pairs of integers. -/
def gaussEquiv : GaussianInt ≃ ℤ × ℤ where
  toFun z := (z.re, z.im)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl


end OMAThetaStep

namespace OMAH2Solution

open scoped BigOperators MatrixGroups CongruenceSubgroup

private lemma eps_eq_chi4 {m : ℕ} (h4 : 4 ∣ m) {d : ℤ} (hd : IsCoprime d (m : ℤ)) :
    (ZMod.χ₄ (d : ZMod 4) : ℂ) = OMAThetaStep.eps d := by
  have hd_odd : d % 2 = 1 := by
    by_contra h
    have h2d : (2 : ℤ) ∣ d := by omega
    obtain ⟨k, rfl⟩ := h4
    have h2m : (2 : ℤ) ∣ ((4 * k : ℕ) : ℤ) := ⟨2 * (k : ℤ), by push_cast; ring⟩
    have hu : IsUnit (2 : ℤ) := hd.isUnit_of_dvd' h2d h2m
    rw [Int.isUnit_iff] at hu
    omega
  rcases (by omega : d % 4 = 1 ∨ d % 4 = 3) with hd1 | hd3
  · have hc4 : (d : ZMod 4) = 1 := by
      rw [← ZMod.intCast_mod d 4]
      change ((d % 4 : ℤ) : ZMod 4) = 1
      rw [hd1]
      rfl
    have hchi : ZMod.χ₄ (1 : ZMod 4) = 1 := by decide
    unfold OMAThetaStep.eps
    rw [if_pos hd1, hc4, hchi]
    norm_num
  · have hc4 : (d : ZMod 4) = 3 := by
      rw [← ZMod.intCast_mod d 4]
      change ((d % 4 : ℤ) : ZMod 4) = 3
      rw [hd3]
      rfl
    have hchi : ZMod.χ₄ (3 : ZMod 4) = -1 := by decide
    unfold OMAThetaStep.eps
    rw [if_neg (by omega : d % 4 ≠ 1), hc4, hchi]
    push_cast
    rfl

theorem main_h2 : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R2_H2_R1_H2_R1.H2 := by
  intro m hm h4 w hw
  set φ : ℤ → ℤ → ℂ := fun x y ↦ w (x : ZMod m) (y : ZMod m)
  have hφ : OMAThetaStep.Per m φ := by
    intro a b q
    have hcast : ∀ u : ℤ, ((u + (m : ℤ) * q : ℤ) : ZMod m) = (u : ZMod m) := by
      intro u
      push_cast
      simp
    exact ⟨by dsimp [φ]; rw [hcast], by dsimp [φ]; rw [hcast]⟩
  have hε : ∀ d : ℤ, IsCoprime d (m : ℤ) → ∀ x y : ℤ,
      φ (d * x) (d * y) = OMAThetaStep.eps d * φ x y := by
    intro d hd x y
    dsimp [φ]
    rw [Int.cast_mul, Int.cast_mul, hw d hd (x : ZMod m) (y : ZMod m), eps_eq_chi4 h4 hd]
  refine ⟨OMAThetaStep.cuspTh hm hφ hε, fun τ ↦ ?_⟩
  have hsum := OMAThetaStep.hasSum_coeffTh (hφ.bounded hm) τ
  refine hsum.congr_fun fun n ↦ ?_
  congr 1
  unfold OMAThetaStep.coeffTh
  dsimp [φ]
  ring

end OMAH2Solution

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R2_H2_R1_H2_R1.H2 :=
  OMAH2Solution.main_h2

