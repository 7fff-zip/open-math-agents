import OMAStatements.S_mo_505921
import Mathlib

namespace Gemini3Mo505921

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal

private lemma strictMono_tanh : StrictMono Real.tanh := by
  intro x y hxy
  by_contra h
  push_neg at h
  have hx : Real.tanh x ∈ Set.Ioo (-1 : ℝ) 1 :=
    ⟨Real.neg_one_lt_tanh x, Real.tanh_lt_one x⟩
  have hy : Real.tanh y ∈ Set.Ioo (-1 : ℝ) 1 :=
    ⟨Real.neg_one_lt_tanh y, Real.tanh_lt_one y⟩
  have hle := (Real.artanh_le_artanh_iff hy hx).mpr h
  rw [Real.artanh_tanh, Real.artanh_tanh] at hle
  linarith

private lemma tanh_le_tanh_iff {x y : ℝ} : Real.tanh x ≤ Real.tanh y ↔ x ≤ y :=
  strictMono_tanh.le_iff_le

private lemma tanh_lt_tanh_iff {x y : ℝ} : Real.tanh x < Real.tanh y ↔ x < y :=
  strictMono_tanh.lt_iff_lt

private lemma measurable_tanh : Measurable Real.tanh := by
  have heq : Real.tanh = fun x => (Real.exp x - Real.exp (-x)) / (Real.exp x + Real.exp (-x)) :=
    funext Real.tanh_eq
  rw [heq]
  fun_prop

private lemma abs_tanh_eq_tanh_abs (x : ℝ) : |Real.tanh x| = Real.tanh |x| := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx, abs_of_nonneg]
    rw [← Real.tanh_zero, tanh_le_tanh_iff]
    exact hx
  · rw [abs_of_nonpos hx, abs_of_nonpos]
    · rw [Real.tanh_neg]
    · rw [← Real.tanh_zero, tanh_le_tanh_iff]
      exact hx

private lemma tanh_le_tanh_sq_succ {M : ℝ} (hM : 0 ≤ M) :
    Real.tanh M ≤ (Real.tanh (M + 1)) ^ 2 := by
  have hexp1 : (2 : ℝ) < Real.exp 1 := by
    have h := Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)
    linarith
  have hexp2 : (4 : ℝ) < Real.exp 2 := by
    have h2 : (2 : ℝ) = 1 + 1 := by norm_num
    rw [h2, Real.exp_add]
    nlinarith
  have h1 : Real.exp (-2 * M) ≤ 1 - Real.tanh M := by
    rw [Real.tanh_eq]
    have hp1 : 0 < Real.exp M := Real.exp_pos M
    have hp2 : 0 < Real.exp (-M) := Real.exp_pos (-M)
    have hsum_pos : 0 < Real.exp M + Real.exp (-M) := add_pos hp1 hp2
    have hle : Real.exp (-M) ≤ Real.exp M := Real.exp_le_exp.mpr (by linarith)
    have hsum_le : Real.exp M + Real.exp (-M) ≤ 2 * Real.exp M := by linarith
    have hid : 1 - (Real.exp M - Real.exp (-M)) / (Real.exp M + Real.exp (-M)) =
        2 * Real.exp (-M) / (Real.exp M + Real.exp (-M)) := by
      field_simp
      ring
    rw [hid]
    have hdiv : 2 * Real.exp (-M) / (2 * Real.exp M) ≤
        2 * Real.exp (-M) / (Real.exp M + Real.exp (-M)) :=
      div_le_div_of_nonneg_left (by positivity) hsum_pos hsum_le
    refine le_trans ?_ hdiv
    have heq : 2 * Real.exp (-M) / (2 * Real.exp M) = Real.exp (-2 * M) := by
      rw [mul_div_mul_left _ _ two_ne_zero, ← Real.exp_sub]
      congr 1
      ring
    exact heq.symm.le
  have h2 : 1 - (Real.tanh (M + 1)) ^ 2 < Real.exp (-2 * M) := by
    rw [Real.tanh_eq]
    have ha : 0 < Real.exp (M + 1) := Real.exp_pos (M + 1)
    have hb : 0 < Real.exp (-(M + 1)) := Real.exp_pos (-(M + 1))
    have hab : Real.exp (M + 1) * Real.exp (-(M + 1)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hid : 1 - ((Real.exp (M + 1) - Real.exp (-(M + 1))) /
          (Real.exp (M + 1) + Real.exp (-(M + 1)))) ^ 2 =
        4 / (Real.exp (M + 1) + Real.exp (-(M + 1))) ^ 2 := by
      have hne : Real.exp (M + 1) + Real.exp (-(M + 1)) ≠ 0 := (add_pos ha hb).ne'
      field_simp
      nlinarith [hab]
    rw [hid]
    have hsq : (Real.exp (M + 1)) ^ 2 ≤ (Real.exp (M + 1) + Real.exp (-(M + 1))) ^ 2 := by
      nlinarith
    have hdiv : 4 / (Real.exp (M + 1) + Real.exp (-(M + 1))) ^ 2 ≤
        4 / (Real.exp (M + 1)) ^ 2 :=
      div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos ha) hsq
    refine lt_of_le_of_lt hdiv ?_
    have hmul : (Real.exp (M + 1)) ^ 2 = Real.exp 2 * Real.exp (2 * M) := by
      rw [← Real.exp_nat_mul]
      push_cast
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hmul, div_lt_iff₀ (mul_pos (Real.exp_pos 2) (Real.exp_pos (2 * M)))]
    have hprod : Real.exp (-2 * M) * Real.exp (2 * M) = 1 := by
      rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero]
    calc
      (4 : ℝ) < Real.exp 2 := hexp2
      _ = Real.exp 2 * (Real.exp (-2 * M) * Real.exp (2 * M)) := by rw [hprod, mul_one]
      _ = Real.exp (-2 * M) * (Real.exp 2 * Real.exp (2 * M)) := by ring
  linarith

private lemma gaussian_Ioi_lower (v : ℝ≥0) (hv : v ≠ 0) {a : ℝ} (ha : (v : ℝ) ≤ a) :
    ENNReal.ofReal ((√(2 * π * v))⁻¹ * Real.exp (-(a + 1 - v) ^ 2 / (2 * v))) ≤
      gaussianReal (v : ℝ) v (Set.Ioi a) := by
  rw [gaussianReal_apply_eq_integral _ hv]
  refine ENNReal.ofReal_le_ofReal ?_
  have hsub : Set.Ioc a (a + 1) ⊆ Set.Ioi a := Set.Ioc_subset_Ioi_self
  have hint_mono :
      ∫ x in Set.Ioc a (a + 1), gaussianPDFReal (v : ℝ) v x ≤
        ∫ x in Set.Ioi a, gaussianPDFReal (v : ℝ) v x := by
    refine setIntegral_mono_set (integrable_gaussianPDFReal _ _).integrableOn ?_ hsub.eventuallyLE
    exact ae_of_all _ (gaussianPDFReal_nonneg _ _)
  refine le_trans ?_ hint_mono
  have hvpos : (0 : ℝ) < v := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hconst_le : ∀ x ∈ Set.Ioc a (a + 1),
      (√(2 * π * v))⁻¹ * Real.exp (-(a + 1 - v) ^ 2 / (2 * v)) ≤
        gaussianPDFReal (v : ℝ) v x := by
    intro x hx
    rw [gaussianPDFReal]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    rw [neg_le_neg_iff]
    have hx1 : 0 ≤ x - v := by linarith [hx.1]
    have hx2 : x - v ≤ a + 1 - v := by linarith [hx.2]
    nlinarith
  have hint_const :
      ∫ _ in Set.Ioc a (a + 1),
          (√(2 * π * v))⁻¹ * Real.exp (-(a + 1 - v) ^ 2 / (2 * v)) ≤
        ∫ x in Set.Ioc a (a + 1), gaussianPDFReal (v : ℝ) v x := by
    refine setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      (integrable_gaussianPDFReal _ _).integrableOn measurableSet_Ioc hconst_le
  refine le_trans ?_ hint_const
  rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioc,
    ENNReal.toReal_ofReal (by linarith)]
  ring_nf
  exact le_rfl

private lemma gaussian_Ici_lower (v : ℝ≥0) (hv : v ≠ 0) {a : ℝ} (ha : (v : ℝ) ≤ a) :
    ENNReal.ofReal ((√(2 * π * v))⁻¹ * Real.exp (-(a + 1 - v) ^ 2 / (2 * v))) ≤
      gaussianReal (v : ℝ) v (Set.Ici a) :=
  le_trans (gaussian_Ioi_lower v hv ha) (measure_mono Set.Ioi_subset_Ici_self)

private lemma gaussian_Iic_neg_lower (v : ℝ≥0) (hv : v ≠ 0) {a : ℝ} (ha : 0 ≤ a) :
    ENNReal.ofReal ((√(2 * π * v))⁻¹ * Real.exp (-(a + 1 + v) ^ 2 / (2 * v))) ≤
      gaussianReal (v : ℝ) v (Set.Iic (-a)) := by
  rw [gaussianReal_apply_eq_integral _ hv]
  refine ENNReal.ofReal_le_ofReal ?_
  have hsub : Set.Icc (-(a + 1)) (-a) ⊆ Set.Iic (-a) := Set.Icc_subset_Iic_self
  have hint_mono :
      ∫ x in Set.Icc (-(a + 1)) (-a), gaussianPDFReal (v : ℝ) v x ≤
        ∫ x in Set.Iic (-a), gaussianPDFReal (v : ℝ) v x := by
    refine setIntegral_mono_set (integrable_gaussianPDFReal _ _).integrableOn ?_ hsub.eventuallyLE
    exact ae_of_all _ (gaussianPDFReal_nonneg _ _)
  refine le_trans ?_ hint_mono
  have hvpos : (0 : ℝ) < v := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hconst_le : ∀ x ∈ Set.Icc (-(a + 1)) (-a),
      (√(2 * π * v))⁻¹ * Real.exp (-(a + 1 + v) ^ 2 / (2 * v)) ≤
        gaussianPDFReal (v : ℝ) v x := by
    intro x hx
    rw [gaussianPDFReal]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    rw [neg_le_neg_iff]
    have hx1 : -(a + 1 + v) ≤ x - v := by linarith [hx.1]
    have hx2 : x - v ≤ 0 := by linarith [hx.2, v.coe_nonneg]
    nlinarith
  have hint_const :
      ∫ _ in Set.Icc (-(a + 1)) (-a),
          (√(2 * π * v))⁻¹ * Real.exp (-(a + 1 + v) ^ 2 / (2 * v)) ≤
        ∫ x in Set.Icc (-(a + 1)) (-a), gaussianPDFReal (v : ℝ) v x := by
    refine setIntegral_mono_on (integrableOn_const (hs := measure_Icc_lt_top.ne))
      (integrable_gaussianPDFReal _ _).integrableOn measurableSet_Icc hconst_le
  refine le_trans ?_ hint_const
  rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc,
    ENNReal.toReal_ofReal (by linarith)]
  ring_nf
  exact le_rfl

private lemma gaussian_Iic_neg_upper (v : ℝ≥0) (hv : v ≠ 0) {M : ℝ} (hM : 0 ≤ M) :
    gaussianReal (v : ℝ) v (Set.Iic (-M)) ≤
      ENNReal.ofReal ((√(2 * π * v))⁻¹ * Real.exp (-(M + v) ^ 2 / (2 * v))) := by
  rw [gaussianReal_apply_eq_integral _ hv]
  refine ENNReal.ofReal_le_ofReal ?_
  have hvpos : (0 : ℝ) < v := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  let C : ℝ := (√(2 * π * v))⁻¹ * Real.exp (-(M + v) ^ 2 / (2 * v) + M)
  have hpt : ∀ x ∈ Set.Iic (-M), gaussianPDFReal (v : ℝ) v x ≤ C * Real.exp x := by
    intro x hx
    dsimp [C]
    rw [gaussianPDFReal, mul_assoc (√(2 * π * v))⁻¹ _ _, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    have hx' : x ≤ -M := Set.mem_Iic.mp hx
    have hsq : 0 ≤ (x - M) * (x + M) :=
      mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    rw [← sub_nonneg]
    have hid : -(M + v) ^ 2 / (2 * v) + M + x - -(x - v) ^ 2 / (2 * v) =
        (x - M) * (x + M) / (2 * v) := by
      have hvne : (v : ℝ) ≠ 0 := hvpos.ne'
      field_simp
      ring
    rw [hid]
    exact div_nonneg hsq (by positivity)
  have hint :
      ∫ x in Set.Iic (-M), gaussianPDFReal (v : ℝ) v x ≤
        ∫ x in Set.Iic (-M), C * Real.exp x := by
    refine setIntegral_mono_on (integrable_gaussianPDFReal _ _).integrableOn
      ((integrableOn_exp_Iic (-M)).const_mul C) measurableSet_Iic hpt
  refine le_trans hint ?_
  rw [integral_const_mul, integral_exp_Iic (-M)]
  dsimp [C]
  rw [mul_assoc, ← Real.exp_add]
  ring_nf
  exact le_rfl

private lemma gaussian_Ioi_upper (v : ℝ≥0) (hv : v ≠ 0) {M : ℝ} (hM : 2 * (v : ℝ) ≤ M) :
    gaussianReal (v : ℝ) v (Set.Ioi M) ≤
      ENNReal.ofReal ((√(2 * π * v))⁻¹ * Real.exp (-(M - v) ^ 2 / (2 * v))) := by
  rw [gaussianReal_apply_eq_integral _ hv]
  refine ENNReal.ofReal_le_ofReal ?_
  have hvpos : (0 : ℝ) < v := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  let C : ℝ := (√(2 * π * v))⁻¹ * Real.exp (-(M - v) ^ 2 / (2 * v) + M)
  have hpt : ∀ x ∈ Set.Ioi M, gaussianPDFReal (v : ℝ) v x ≤ C * Real.exp (-x) := by
    intro x hx
    dsimp [C]
    rw [gaussianPDFReal, mul_assoc (√(2 * π * v))⁻¹ _ _, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    have hx' : M < x := Set.mem_Ioi.mp hx
    have hsq : 0 ≤ (x - M) * (x + M - 4 * v) := mul_nonneg (by linarith) (by linarith)
    rw [← sub_nonneg]
    have hid : -(M - v) ^ 2 / (2 * v) + M + -x - -(x - v) ^ 2 / (2 * v) =
        (x - M) * (x + M - 4 * v) / (2 * v) := by
      have hvne : (v : ℝ) ≠ 0 := hvpos.ne'
      field_simp
      ring
    rw [hid]
    exact div_nonneg hsq (by positivity)
  have hint :
      ∫ x in Set.Ioi M, gaussianPDFReal (v : ℝ) v x ≤
        ∫ x in Set.Ioi M, C * Real.exp (-x) := by
    refine setIntegral_mono_on (integrable_gaussianPDFReal _ _).integrableOn
      ((integrableOn_exp_neg_Ioi M).const_mul C) measurableSet_Ioi hpt
  refine le_trans hint ?_
  rw [integral_const_mul, integral_exp_neg_Ioi M]
  dsimp [C]
  rw [mul_assoc, ← Real.exp_add]
  ring_nf
  exact le_rfl

private lemma gaussian_Iic_zero_eq_half_sub (v : ℝ≥0) (hv : v ≠ 0) :
    (gaussianReal (v : ℝ) v (Set.Iic 0)).toReal =
      1 / 2 - ∫ x in Set.Ioc (-(v : ℝ)) 0, gaussianPDFReal 0 v x := by
  have : NullSingletonClass (gaussianReal 0 v) := nullSingletonClass_gaussianReal hv
  have hneg : (gaussianReal 0 v).map (fun x ↦ -x) = gaussianReal 0 v := by
    simpa using gaussianReal_map_neg (μ := 0) (v := v)
  have hsym : gaussianReal 0 v (Set.Iic 0) = gaussianReal 0 v (Set.Ici 0) := by
    conv_lhs => rw [← hneg]
    rw [Measure.map_apply (by fun_prop) measurableSet_Iic]
    congr 1
    ext x
    simp
  have hinter : Set.Iic (0 : ℝ) ∩ Set.Ici 0 = {0} := by
    ext x
    simp [le_antisymm_iff]
  have hunion :
      gaussianReal 0 v Set.univ + gaussianReal 0 v {0} =
        gaussianReal 0 v (Set.Iic 0) + gaussianReal 0 v (Set.Ici 0) := by
    rw [← Set.Iic_union_Ici (a := (0 : ℝ)), ← hinter]
    exact measure_union_add_inter (Set.Iic 0) measurableSet_Ici
  rw [measure_univ, measure_singleton, add_zero, ← hsym] at hunion
  have hhalf_toReal : (gaussianReal 0 v (Set.Iic 0)).toReal = 1 / 2 := by
    have hne : gaussianReal 0 v (Set.Iic 0) ≠ ⊤ := measure_ne_top _ _
    have := congrArg ENNReal.toReal hunion
    rw [ENNReal.toReal_add hne hne, ENNReal.toReal_one] at this
    linarith
  have hmap : (gaussianReal (v : ℝ) v).map (· - (v : ℝ)) = gaussianReal 0 v := by
    simpa [sub_self] using gaussianReal_map_sub_const (μ := (v : ℝ)) (v := v) (v : ℝ)
  have hshift : gaussianReal (v : ℝ) v (Set.Iic 0) = gaussianReal 0 v (Set.Iic (-(v : ℝ))) := by
    rw [← hmap, Measure.map_apply (by fun_prop) measurableSet_Iic]
    congr 1
    ext x
    simp only [Set.mem_preimage, Set.mem_Iic]
    constructor <;> intro h <;> linarith
  have hsplit : Set.Iic (0 : ℝ) = Set.Iic (-(v : ℝ)) ∪ Set.Ioc (-(v : ℝ)) 0 := by
    ext x
    simp only [Set.mem_Iic, Set.mem_union, Set.mem_Ioc]
    have hv0 : -(v : ℝ) ≤ 0 := by linarith [v.coe_nonneg]
    constructor
    · intro hx
      rcases le_or_gt x (-(v : ℝ)) with h | h
      · exact Or.inl h
      · exact Or.inr ⟨h, hx⟩
    · rintro (h | ⟨_, h⟩)
      · exact le_trans h hv0
      · exact h
  have hdisj : Disjoint (Set.Iic (-(v : ℝ))) (Set.Ioc (-(v : ℝ)) 0) :=
    Set.disjoint_left.mpr fun x hx1 hx2 => by linarith [hx1.out, hx2.1]
  have hadd :
      gaussianReal 0 v (Set.Iic 0) =
        gaussianReal 0 v (Set.Iic (-(v : ℝ))) + gaussianReal 0 v (Set.Ioc (-(v : ℝ)) 0) := by
    rw [hsplit]
    exact measure_union hdisj measurableSet_Ioc
  rw [← hshift] at hadd
  have hIoc_eq :
      (gaussianReal 0 v (Set.Ioc (-(v : ℝ)) 0)).toReal =
        ∫ x in Set.Ioc (-(v : ℝ)) 0, gaussianPDFReal 0 v x := by
    rw [gaussianReal_apply_eq_integral _ hv, ENNReal.toReal_ofReal]
    exact setIntegral_nonneg measurableSet_Ioc fun x _ => gaussianPDFReal_nonneg _ _ x
  have hne1 : gaussianReal (v : ℝ) v (Set.Iic 0) ≠ ⊤ := measure_ne_top _ _
  have hne2 : gaussianReal 0 v (Set.Ioc (-(v : ℝ)) 0) ≠ ⊤ := measure_ne_top _ _
  have htoReal := congrArg ENNReal.toReal hadd
  rw [ENNReal.toReal_add hne1 hne2, hIoc_eq, hhalf_toReal] at htoReal
  linarith

private lemma step1_lower_bound (g gX : ℝ≥0) (hg : 0 < g) (hgX : 0 < gX)
    (hdom : ∀ t ∈ Set.Ioo (-1 : ℝ) 1,
      ((gaussianReal (g : ℝ) g).prod (gaussianReal (g : ℝ) g))
          {p : ℝ × ℝ | Real.tanh p.1 * Real.tanh p.2 ≤ t} ≤
        gaussianReal (gX : ℝ) gX {x : ℝ | Real.tanh x ≤ t}) :
    (g : ℝ) / 2 ≤ (gX : ℝ) := by
  by_contra hlt
  push Not at hlt
  have hg_ne : g ≠ 0 := hg.ne'
  have hgX_ne : gX ≠ 0 := hgX.ne'
  have hgpos : (0 : ℝ) < g := hg
  have hgXpos : (0 : ℝ) < gX := hgX
  let cg : ℝ := (√(2 * π * g))⁻¹
  let cX : ℝ := (√(2 * π * gX))⁻¹
  have hcg_pos : 0 < cg := by dsimp [cg]; positivity
  have hcX_pos : 0 < cX := by dsimp [cX]; positivity
  let d : ℝ := 1 / (2 * (gX : ℝ)) - 1 / (g : ℝ)
  have hd_pos : 0 < d := by
    dsimp [d]
    rw [sub_pos, div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith
  let b : ℝ := 4 / (g : ℝ) - 1
  let e : ℝ := 4 / (g : ℝ) + (g : ℝ) - (gX : ℝ) / 2
  let R : ℝ := cX / cg ^ 2
  have hR_pos : 0 < R := by dsimp [R]; positivity
  let M : ℝ := max (max 1 (g : ℝ)) (max ((b + 1) / d) (e + R))
  have hM1 : 1 ≤ M := le_trans (le_max_left _ _) (le_max_left _ _)
  have hMg : (g : ℝ) ≤ M := le_trans (le_max_right _ _) (le_max_left _ _)
  have hM0 : 0 ≤ M := by linarith
  have hMb : b + 1 ≤ d * M := by
    have h1 : (b + 1) / d ≤ max ((b + 1) / d) (e + R) := le_max_left _ _
    have h2 : max ((b + 1) / d) (e + R) ≤ M := le_max_right _ _
    rw [mul_comm]
    exact (div_le_iff₀ hd_pos).mp (le_trans h1 h2)
  have hMe : e + R ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
  have hset_sub :
      Set.Ici (M + 1) ×ˢ Set.Iic (-(M + 1)) ⊆
        {p : ℝ × ℝ | Real.tanh p.1 * Real.tanh p.2 ≤ -Real.tanh M} := by
    intro p hp
    rcases hp with ⟨hp1, hp2⟩
    simp only [Set.mem_Ici, Set.mem_Iic] at hp1 hp2
    simp only [Set.mem_setOf_eq]
    have ht1 : Real.tanh (M + 1) ≤ Real.tanh p.1 := tanh_le_tanh_iff.mpr hp1
    have ht1_pos : 0 < Real.tanh (M + 1) := by
      rw [← Real.tanh_zero, tanh_lt_tanh_iff]
      linarith
    have ht2 : Real.tanh p.2 ≤ Real.tanh (-(M + 1)) := tanh_le_tanh_iff.mpr hp2
    have ht2_neg : Real.tanh (-(M + 1)) < 0 := by
      rw [← Real.tanh_zero, tanh_lt_tanh_iff]
      linarith
    have hprod1 : Real.tanh p.1 * Real.tanh p.2 ≤
        Real.tanh (M + 1) * Real.tanh (-(M + 1)) := by
      have h1 : 0 ≤ -Real.tanh (-(M + 1)) := by linarith
      have h2 : -Real.tanh (-(M + 1)) ≤ -Real.tanh p.2 := by linarith
      have hm := mul_le_mul ht1 h2 h1 (le_trans ht1_pos.le ht1)
      linarith
    have hprod2 : Real.tanh (M + 1) * Real.tanh (-(M + 1)) = -(Real.tanh (M + 1)) ^ 2 := by
      rw [Real.tanh_neg]
      ring
    have hsq := tanh_le_tanh_sq_succ hM0
    linarith
  have ht_mem : -Real.tanh M ∈ Set.Ioo (-1 : ℝ) 1 := by
    have h1 := Real.neg_one_lt_tanh M
    have h2 := Real.tanh_lt_one M
    constructor <;> linarith
  have hmeas_le :
      gaussianReal (g : ℝ) g (Set.Ici (M + 1)) * gaussianReal (g : ℝ) g (Set.Iic (-(M + 1))) ≤
        gaussianReal (gX : ℝ) gX (Set.Iic (-M)) := by
    rw [← Measure.prod_prod]
    refine le_trans (measure_mono hset_sub) ?_
    refine le_trans (hdom (-Real.tanh M) ht_mem) ?_
    have heq : {x : ℝ | Real.tanh x ≤ -Real.tanh M} = Set.Iic (-M) := by
      ext x
      simp only [Set.mem_setOf_eq, Set.mem_Iic, ← Real.tanh_neg, tanh_le_tanh_iff]
    rw [heq]
  have hL1 := gaussian_Ici_lower g hg_ne (a := M + 1) (by linarith)
  have hL2 := gaussian_Iic_neg_lower g hg_ne (a := M + 1) (by linarith)
  have hM2a : M + 1 + 1 - (g : ℝ) = M + 2 - g := by ring
  have hM2b : M + 1 + 1 + (g : ℝ) = M + 2 + g := by ring
  rw [hM2a] at hL1
  rw [hM2b] at hL2
  have hR1 := gaussian_Iic_neg_upper gX hgX_ne hM0
  have hcomb :
      ENNReal.ofReal (cg * Real.exp (-(M + 2 - g) ^ 2 / (2 * g))) *
          ENNReal.ofReal (cg * Real.exp (-(M + 2 + g) ^ 2 / (2 * g))) ≤
        ENNReal.ofReal (cX * Real.exp (-(M + gX) ^ 2 / (2 * gX))) :=
    le_trans (mul_le_mul' hL1 hL2) (le_trans hmeas_le hR1)
  rw [← ENNReal.ofReal_mul (by positivity)] at hcomb
  have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hcomb
  have hL_eq :
      cg * Real.exp (-(M + 2 - g) ^ 2 / (2 * g)) *
          (cg * Real.exp (-(M + 2 + g) ^ 2 / (2 * g))) =
        cg ^ 2 * Real.exp (-(M + 2) ^ 2 / g - g) := by
    rw [show cg * Real.exp (-(M + 2 - g) ^ 2 / (2 * g)) *
          (cg * Real.exp (-(M + 2 + g) ^ 2 / (2 * g))) =
        cg ^ 2 * (Real.exp (-(M + 2 - g) ^ 2 / (2 * g)) *
          Real.exp (-(M + 2 + g) ^ 2 / (2 * g))) by ring]
    congr 1
    rw [← Real.exp_add]
    congr 1
    have hgnz : (g : ℝ) ≠ 0 := hgpos.ne'
    field_simp
    ring
  rw [hL_eq] at hreal
  have hexp_bound :
      -(M + gX) ^ 2 / (2 * gX) + ((M + 2) ^ 2 / g + g) ≤ -R := by
    have hid :
        -(M + gX) ^ 2 / (2 * gX) + ((M + 2) ^ 2 / g + g) =
          M * (-d * M + b) + e := by
      dsimp [d, b, e]
      have hgXnz : (gX : ℝ) ≠ 0 := hgXpos.ne'
      have hgnz : (g : ℝ) ≠ 0 := hgpos.ne'
      field_simp
      ring
    rw [hid]
    have h1 : -d * M + b ≤ -1 := by linarith
    have h2 : M * (-d * M + b) ≤ M * (-1) := mul_le_mul_of_nonneg_left h1 hM0
    linarith
  have hmult :
      cg ^ 2 ≤ cX * Real.exp (-(M + gX) ^ 2 / (2 * gX) + ((M + 2) ^ 2 / g + g)) := by
    have hpos : 0 < Real.exp ((M + 2) ^ 2 / g + g) := Real.exp_pos _
    have hm := mul_le_mul_of_nonneg_right hreal hpos.le
    have hLHS :
        cg ^ 2 * Real.exp (-(M + 2) ^ 2 / g - g) * Real.exp ((M + 2) ^ 2 / g + g) =
          cg ^ 2 := by
      rw [mul_assoc, ← Real.exp_add]
      have : -(M + 2) ^ 2 / (g : ℝ) - g + ((M + 2) ^ 2 / g + g) = 0 := by ring
      rw [this, Real.exp_zero, mul_one]
    have hRHS :
        cX * Real.exp (-(M + gX) ^ 2 / (2 * gX)) * Real.exp ((M + 2) ^ 2 / g + g) =
          cX * Real.exp (-(M + gX) ^ 2 / (2 * gX) + ((M + 2) ^ 2 / g + g)) := by
      rw [mul_assoc, ← Real.exp_add]
    rw [hLHS, hRHS] at hm
    exact hm
  have hle_R :
      cX * Real.exp (-(M + gX) ^ 2 / (2 * gX) + ((M + 2) ^ 2 / g + g)) ≤
        cX * Real.exp (-R) :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_bound) hcX_pos.le
  have hlt_cg : cX * Real.exp (-R) < cg ^ 2 := by
    have hexpR : R + 1 ≤ Real.exp R := Real.add_one_le_exp R
    have hltR : cX / cg ^ 2 < Real.exp R := by dsimp [R] at *; linarith
    rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos R)]
    have := (div_lt_iff₀ (sq_pos_of_pos hcg_pos)).mp hltR
    linarith
  linarith

private lemma step2_upper_bound (g gX : ℝ≥0) (hg : 0 < g) (hgX : 0 < gX)
    (hdom : ∀ t ∈ Set.Ioo (-1 : ℝ) 1,
      ((gaussianReal (g : ℝ) g).prod (gaussianReal (g : ℝ) g))
          {p : ℝ × ℝ | Real.tanh p.1 * Real.tanh p.2 ≤ t} ≤
        gaussianReal (gX : ℝ) gX {x : ℝ | Real.tanh x ≤ t}) :
    (gX : ℝ) ≤ (g : ℝ) / 2 := by
  by_contra hlt
  push Not at hlt
  have hg_ne : g ≠ 0 := hg.ne'
  have hgX_ne : gX ≠ 0 := hgX.ne'
  have hgpos : (0 : ℝ) < g := hg
  have hgXpos : (0 : ℝ) < gX := hgX
  let cg : ℝ := (√(2 * π * g))⁻¹
  let cX : ℝ := (√(2 * π * gX))⁻¹
  have hcg_pos : 0 < cg := by dsimp [cg]; positivity
  have hcX_pos : 0 < cX := by dsimp [cX]; positivity
  let d : ℝ := 1 / (g : ℝ) - 1 / (2 * (gX : ℝ))
  have hd_pos : 0 < d := by
    dsimp [d]
    rw [sub_pos, div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith
  let b : ℝ := 2 + (1 - (gX : ℝ)) / (gX : ℝ)
  let e : ℝ := (1 - (gX : ℝ)) ^ 2 / (2 * (gX : ℝ)) - (g : ℝ)
  let R : ℝ := 4 * cg ^ 2 / cX
  have hR_pos : 0 < R := by dsimp [R]; positivity
  let M : ℝ := max (max (2 * (g : ℝ)) (gX : ℝ)) (max 1 (max ((b + 1) / d) (e + R)))
  have hM2g : 2 * (g : ℝ) ≤ M := le_trans (le_max_left _ _) (le_max_left _ _)
  have hMgX : (gX : ℝ) ≤ M := le_trans (le_max_right _ _) (le_max_left _ _)
  have hM1 : 1 ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
  have hMpos : 0 < M := by linarith
  have hMb : b + 1 ≤ d * M := by
    have h1 : (b + 1) / d ≤ max ((b + 1) / d) (e + R) := le_max_left _ _
    have h2 : max ((b + 1) / d) (e + R) ≤ max 1 (max ((b + 1) / d) (e + R)) := le_max_right _ _
    have h3 : max 1 (max ((b + 1) / d) (e + R)) ≤ M := le_max_right _ _
    rw [mul_comm]
    exact (div_le_iff₀ hd_pos).mp (le_trans h1 (le_trans h2 h3))
  have hMe : e + R ≤ M := by
    have h1 : e + R ≤ max ((b + 1) / d) (e + R) := le_max_right _ _
    have h2 : max ((b + 1) / d) (e + R) ≤ max 1 (max ((b + 1) / d) (e + R)) := le_max_right _ _
    have h3 : max 1 (max ((b + 1) / d) (e + R)) ≤ M := le_max_right _ _
    exact le_trans h1 (le_trans h2 h3)
  have ht_mem : Real.tanh M ∈ Set.Ioo (-1 : ℝ) 1 :=
    ⟨Real.neg_one_lt_tanh M, Real.tanh_lt_one M⟩
  have hdomM := hdom (Real.tanh M) ht_mem
  have hmeas_X : MeasurableSet {x : ℝ | Real.tanh x ≤ Real.tanh M} :=
    measurableSet_le measurable_tanh measurable_const
  have hmeas_P : MeasurableSet {p : ℝ × ℝ | Real.tanh p.1 * Real.tanh p.2 ≤ Real.tanh M} :=
    measurableSet_le
      ((measurable_tanh.comp measurable_fst).mul (measurable_tanh.comp measurable_snd))
      measurable_const
  have hcompl :
      gaussianReal (gX : ℝ) gX ({x : ℝ | Real.tanh x ≤ Real.tanh M}ᶜ) ≤
        ((gaussianReal (g : ℝ) g).prod (gaussianReal (g : ℝ) g))
          ({p : ℝ × ℝ | Real.tanh p.1 * Real.tanh p.2 ≤ Real.tanh M}ᶜ) := by
    rw [measure_compl hmeas_X (measure_ne_top _ _), measure_compl hmeas_P (measure_ne_top _ _)]
    simp only [measure_univ]
    exact tsub_le_tsub_left hdomM 1
  have hcompl_X :
      {x : ℝ | Real.tanh x ≤ Real.tanh M}ᶜ = Set.Ioi M := by
    ext x
    simp only [Set.mem_compl_iff, Set.mem_setOf_eq, not_le, Set.mem_Ioi, tanh_lt_tanh_iff]
  have hcompl_P :
      {p : ℝ × ℝ | Real.tanh p.1 * Real.tanh p.2 ≤ Real.tanh M}ᶜ ⊆
        (Set.Ioi M ∪ Set.Iio (-M)) ×ˢ (Set.Ioi M ∪ Set.Iio (-M)) := by
    intro p hp
    simp only [Set.mem_compl_iff, Set.mem_setOf_eq, not_le] at hp
    have htM_pos : 0 < Real.tanh M := by rw [← Real.tanh_zero, tanh_lt_tanh_iff]; exact hMpos
    have habs_prod : Real.tanh M < |Real.tanh p.1| * |Real.tanh p.2| := by
      rw [← abs_mul]
      exact lt_of_lt_of_le hp (le_abs_self _)
    have h1 : Real.tanh M < |Real.tanh p.1| := by
      have hle : |Real.tanh p.1| * |Real.tanh p.2| ≤ |Real.tanh p.1| :=
        mul_le_of_le_one_right (abs_nonneg _) (Real.abs_tanh_lt_one p.2).le
      exact lt_of_lt_of_le habs_prod hle
    have h2 : Real.tanh M < |Real.tanh p.2| := by
      have hle : |Real.tanh p.1| * |Real.tanh p.2| ≤ |Real.tanh p.2| :=
        mul_le_of_le_one_left (abs_nonneg _) (Real.abs_tanh_lt_one p.1).le
      exact lt_of_lt_of_le habs_prod hle
    rw [abs_tanh_eq_tanh_abs, tanh_lt_tanh_iff, lt_abs] at h1 h2
    simp only [Set.mem_prod, Set.mem_union, Set.mem_Ioi, Set.mem_Iio]
    refine ⟨?_, ?_⟩
    · rcases h1 with h | h
      · exact Or.inl h
      · exact Or.inr (by linarith)
    · rcases h2 with h | h
      · exact Or.inl h
      · exact Or.inr (by linarith)
  rw [hcompl_X] at hcompl
  have hprod_le :
      gaussianReal (gX : ℝ) gX (Set.Ioi M) ≤
        (gaussianReal (g : ℝ) g (Set.Ioi M) + gaussianReal (g : ℝ) g (Set.Iic (-M))) ^ 2 := by
    refine le_trans hcompl ?_
    refine le_trans (measure_mono hcompl_P) ?_
    rw [Measure.prod_prod, sq]
    refine mul_le_mul' ?_ ?_ <;>
    exact le_trans (measure_union_le _ _) (add_le_add_right (measure_mono Set.Iio_subset_Iic_self) _)
  have hL := gaussian_Ioi_lower gX hgX_ne hMgX
  have hR1 := gaussian_Ioi_upper g hg_ne hM2g
  have hR2 := gaussian_Iic_neg_upper g hg_ne hMpos.le
  have hR2' :
      ENNReal.ofReal (cg * Real.exp (-(M + g) ^ 2 / (2 * g))) ≤
        ENNReal.ofReal (cg * Real.exp (-(M - g) ^ 2 / (2 * g))) := by
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hcg_pos.le)
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    rw [neg_le_neg_iff]
    nlinarith [hMpos.le, hgpos.le]
  have hcomb :
      ENNReal.ofReal (cX * Real.exp (-(M + 1 - gX) ^ 2 / (2 * gX))) ≤
        (ENNReal.ofReal (cg * Real.exp (-(M - g) ^ 2 / (2 * g))) +
          ENNReal.ofReal (cg * Real.exp (-(M - g) ^ 2 / (2 * g)))) ^ 2 := by
    refine le_trans hL (le_trans hprod_le ?_)
    gcongr
    exact le_trans hR2 hR2'
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← two_mul, ← ENNReal.ofReal_pow (by positivity)] at hcomb
  have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hcomb
  have hR_eq :
      (2 * (cg * Real.exp (-(M - g) ^ 2 / (2 * g)))) ^ 2 =
        4 * cg ^ 2 * Real.exp (-(M - g) ^ 2 / g) := by
    have hexp2 : Real.exp (-(M - g) ^ 2 / (2 * g)) ^ 2 =
        Real.exp (-(M - g) ^ 2 / g) := by
      rw [sq, ← Real.exp_add]
      congr 1
      ring
    calc
      (2 * (cg * Real.exp (-(M - g) ^ 2 / (2 * g)))) ^ 2 =
          4 * cg ^ 2 * (Real.exp (-(M - g) ^ 2 / (2 * g))) ^ 2 := by ring
      _ = 4 * cg ^ 2 * Real.exp (-(M - g) ^ 2 / g) := by rw [hexp2]
  rw [hR_eq] at hreal
  have hexp_bound :
      -(M - g) ^ 2 / g + (M + 1 - gX) ^ 2 / (2 * gX) ≤ -R := by
    have hid :
        -(M - g) ^ 2 / g + (M + 1 - gX) ^ 2 / (2 * gX) =
          M * (-d * M + b) + e := by
      dsimp [d, b, e]
      have hgXnz : (gX : ℝ) ≠ 0 := hgXpos.ne'
      have hgnz : (g : ℝ) ≠ 0 := hgpos.ne'
      field_simp
      ring
    rw [hid]
    have h1 : -d * M + b ≤ -1 := by linarith
    have h2 : M * (-d * M + b) ≤ M * (-1) := mul_le_mul_of_nonneg_left h1 hMpos.le
    linarith
  have hmult :
      cX ≤ 4 * cg ^ 2 * Real.exp (-(M - g) ^ 2 / g + (M + 1 - gX) ^ 2 / (2 * gX)) := by
    have hpos : 0 < Real.exp ((M + 1 - gX) ^ 2 / (2 * gX)) := Real.exp_pos _
    have hm := mul_le_mul_of_nonneg_right hreal hpos.le
    have hLHS :
        cX * Real.exp (-(M + 1 - gX) ^ 2 / (2 * gX)) * Real.exp ((M + 1 - gX) ^ 2 / (2 * gX)) =
          cX := by
      rw [mul_assoc, ← Real.exp_add]
      have : -(M + 1 - (gX : ℝ)) ^ 2 / (2 * gX) + (M + 1 - gX) ^ 2 / (2 * gX) = 0 := by ring
      rw [this, Real.exp_zero, mul_one]
    have hRHS :
        4 * cg ^ 2 * Real.exp (-(M - g) ^ 2 / g) * Real.exp ((M + 1 - gX) ^ 2 / (2 * gX)) =
          4 * cg ^ 2 * Real.exp (-(M - g) ^ 2 / g + (M + 1 - gX) ^ 2 / (2 * gX)) := by
      rw [mul_assoc, ← Real.exp_add]
    rw [hLHS, hRHS] at hm
    exact hm
  have hle_R :
      4 * cg ^ 2 * Real.exp (-(M - g) ^ 2 / g + (M + 1 - gX) ^ 2 / (2 * gX)) ≤
        4 * cg ^ 2 * Real.exp (-R) :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_bound) (by positivity)
  have hlt_cX : 4 * cg ^ 2 * Real.exp (-R) < cX := by
    have hexpR : R + 1 ≤ Real.exp R := Real.add_one_le_exp R
    have hltR : 4 * cg ^ 2 / cX < Real.exp R := by dsimp [R] at *; linarith
    rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos R)]
    have := (div_lt_iff₀ hcX_pos).mp hltR
    linarith
  linarith

theorem disproof :
    ¬ (∀ gY gZ : ℝ≥0, 0 < gY → 0 < gZ →
      ∃ gX : ℝ≥0, 0 < gX ∧
        ∀ t ∈ Set.Ioo (-1 : ℝ) 1,
          ((gaussianReal gY gY).prod (gaussianReal gZ gZ))
              {p : ℝ × ℝ | Real.tanh p.1 * Real.tanh p.2 ≤ t} ≤
            gaussianReal gX gX {x : ℝ | Real.tanh x ≤ t}) := by
  intro hmain
  let g : ℝ≥0 := ⟨1 / 10000, by norm_num⟩
  have hg : 0 < g := by change (0 : ℝ) < 1 / 10000; norm_num
  have hg_ne : g ≠ 0 := hg.ne'
  obtain ⟨gX, hgX, hdom⟩ := hmain g g hg hg
  have hgX_ne : gX ≠ 0 := hgX.ne'
  have h1 := step1_lower_bound g gX hg hgX hdom
  have h2 := step2_upper_bound g gX hg hgX hdom
  have hg_coe : (g : ℝ) = 1 / 10000 := rfl
  have hgX_coe : (gX : ℝ) = 1 / 20000 := by linarith
  have hdom0 := hdom 0 (by norm_num)
  let A1 : Set (ℝ × ℝ) := Set.Iio 0 ×ˢ Set.Ioi 0
  let A2 : Set (ℝ × ℝ) := Set.Ioi 0 ×ˢ Set.Iio 0
  have hdisj : Disjoint A1 A2 := by
    rw [Set.disjoint_left]
    intro p hp1 hp2
    linarith [Set.mem_Iio.mp hp1.1, Set.mem_Ioi.mp hp2.1]
  have hmeas_A2 : MeasurableSet A2 := measurableSet_Ioi.prod measurableSet_Iio
  have hsub0 : A1 ∪ A2 ⊆ {p : ℝ × ℝ | Real.tanh p.1 * Real.tanh p.2 ≤ 0} := by
    intro p hp
    change Real.tanh p.1 * Real.tanh p.2 ≤ 0
    rcases hp with ⟨hp1, hp2⟩ | ⟨hp1, hp2⟩
    · have ht1 : Real.tanh p.1 < 0 := by rw [← Real.tanh_zero, tanh_lt_tanh_iff]; exact hp1
      have ht2 : 0 < Real.tanh p.2 := by rw [← Real.tanh_zero, tanh_lt_tanh_iff]; exact hp2
      exact (mul_neg_of_neg_of_pos ht1 ht2).le
    · have ht1 : 0 < Real.tanh p.1 := by rw [← Real.tanh_zero, tanh_lt_tanh_iff]; exact hp1
      have ht2 : Real.tanh p.2 < 0 := by rw [← Real.tanh_zero, tanh_lt_tanh_iff]; exact hp2
      exact (mul_neg_of_pos_of_neg ht1 ht2).le
  have hRHS0 : {x : ℝ | Real.tanh x ≤ 0} = Set.Iic 0 := by
    ext x
    change Real.tanh x ≤ 0 ↔ x ≤ 0
    nth_rw 1 [← Real.tanh_zero]
    exact tanh_le_tanh_iff
  rw [hRHS0] at hdom0
  have hLHS_enn :
      gaussianReal (g : ℝ) g (Set.Iio 0) * gaussianReal (g : ℝ) g (Set.Ioi 0) +
          gaussianReal (g : ℝ) g (Set.Ioi 0) * gaussianReal (g : ℝ) g (Set.Iio 0) ≤
        gaussianReal (gX : ℝ) gX (Set.Iic 0) := by
    refine le_trans ?_ (le_trans (measure_mono hsub0) hdom0)
    rw [measure_union hdisj hmeas_A2, Measure.prod_prod, Measure.prod_prod]
  have : NullSingletonClass (gaussianReal (g : ℝ) g) := nullSingletonClass_gaussianReal hg_ne
  have hIio_eq : gaussianReal (g : ℝ) g (Set.Iio 0) = gaussianReal (g : ℝ) g (Set.Iic 0) := by
    rw [← Set.Iio_union_right, measure_union (Set.disjoint_singleton_right.mpr Set.self_notMem_Iio)
      (measurableSet_singleton 0), measure_singleton, add_zero]
  have hIoi_eq :
      (gaussianReal (g : ℝ) g (Set.Ioi 0)).toReal =
        1 - (gaussianReal (g : ℝ) g (Set.Iic 0)).toReal := by
    have hcomp : Set.Ioi (0 : ℝ) = (Set.Iic 0)ᶜ := by ext x; simp
    rw [hcomp, measure_compl measurableSet_Iic (measure_ne_top _ _), measure_univ]
    have hle1 : gaussianReal (g : ℝ) g (Set.Iic 0) ≤ 1 := by
      rw [← measure_univ (μ := gaussianReal (g : ℝ) g)]
      exact measure_mono (Set.subset_univ _)
    rw [ENNReal.toReal_sub_of_le hle1 (by simp)]
    simp
  rw [hIio_eq] at hLHS_enn
  let p : ℝ := (gaussianReal (g : ℝ) g (Set.Iic 0)).toReal
  let q : ℝ := (gaussianReal (gX : ℝ) gX (Set.Iic 0)).toReal
  have hpq_le : 2 * p * (1 - p) ≤ q := by
    have htoReal := ENNReal.toReal_mono (measure_ne_top _ _) hLHS_enn
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))
        (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)),
      ENNReal.toReal_mul, ENNReal.toReal_mul, hIoi_eq] at htoReal
    change p * (1 - p) + (1 - p) * p ≤ q at htoReal
    linarith
  have hp_eq := gaussian_Iic_zero_eq_half_sub g hg_ne
  have hq_eq := gaussian_Iic_zero_eq_half_sub gX hgX_ne
  have hpi_gt2 : (2 : ℝ) < √(2 * π) := by
    have hpi3 : (3 : ℝ) < π := Real.pi_gt_three
    nth_rw 1 [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
  have hpi_lt3 : √(2 * π) < 3 := by
    have hpi4 : π < 4 := Real.pi_lt_four
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
    exact Real.sqrt_lt_sqrt (by positivity) (by linarith)
  have hp_diff_nonneg : 0 ≤ 1 / 2 - p := by
    change 0 ≤ 1 / 2 - (gaussianReal (g : ℝ) g (Set.Iic 0)).toReal
    rw [hp_eq]
    ring_nf
    exact setIntegral_nonneg measurableSet_Ioc fun x _ => gaussianPDFReal_nonneg _ _ x
  have hp_diff_le : 1 / 2 - p ≤ 1 / 200 := by
    change 1 / 2 - (gaussianReal (g : ℝ) g (Set.Iic 0)).toReal ≤ 1 / 200
    rw [hp_eq]
    have hsub : 1 / 2 - (1 / 2 - ∫ x in Set.Ioc (-(g : ℝ)) 0, gaussianPDFReal 0 g x) =
        ∫ x in Set.Ioc (-(g : ℝ)) 0, gaussianPDFReal 0 g x := by ring
    rw [hsub]
    have hpt : ∀ x ∈ Set.Ioc (-(g : ℝ)) 0, gaussianPDFReal 0 g x ≤ (√(2 * π * g))⁻¹ := by
      intro x _
      rw [gaussianPDFReal]
      have hexp : Real.exp (-(x - 0) ^ 2 / (2 * g)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
      simpa using mul_le_of_le_one_right (by positivity) hexp
    have hint :
        ∫ x in Set.Ioc (-(g : ℝ)) 0, gaussianPDFReal 0 g x ≤
          ∫ _ in Set.Ioc (-(g : ℝ)) 0, (√(2 * π * g))⁻¹ :=
      setIntegral_mono_on (integrable_gaussianPDFReal _ _).integrableOn
        (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc hpt
    refine le_trans hint ?_
    rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioc,
      ENNReal.toReal_ofReal (by linarith [g.coe_nonneg])]
    have hsqrt_g : √(g : ℝ) = 1 / 100 := by
      rw [hg_coe]
      norm_num
    have hprod_sqrt : √(2 * π * g) = √(2 * π) * √(g : ℝ) :=
      Real.sqrt_mul (by positivity) (g : ℝ)
    have hval : (0 - -(g : ℝ)) * (√(2 * π * g))⁻¹ = √(g : ℝ) / √(2 * π) := by
      rw [hprod_sqrt, sub_neg_eq_add, zero_add]
      have hsq : (g : ℝ) = √(g : ℝ) * √(g : ℝ) := (Real.mul_self_sqrt g.coe_nonneg).symm
      have hne : √(g : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hg).ne'
      have hpi_ne : √(2 * π) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      nth_rw 1 [hsq]
      field_simp
    rw [hval, hsqrt_g]
    have hdiv : (1 / 100 : ℝ) / √(2 * π) ≤ (1 / 100 : ℝ) / 2 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hpi_gt2.le
    linarith
  have h2p_lb : 1 / 2 - 1 / 20000 ≤ 2 * p * (1 - p) := by
    have hid : 2 * p * (1 - p) = 1 / 2 - 2 * (1 / 2 - p) ^ 2 := by ring
    rw [hid]
    nlinarith
  have hq_ub : q ≤ 1 / 2 - 1 / 900 := by
    change (gaussianReal (gX : ℝ) gX (Set.Iic 0)).toReal ≤ 1 / 2 - 1 / 900
    rw [hq_eq]
    suffices h : 1 / 900 ≤ ∫ x in Set.Ioc (-(gX : ℝ)) 0, gaussianPDFReal 0 gX x by linarith
    have hpt : ∀ x ∈ Set.Ioc (-(gX : ℝ)) 0,
        (√(2 * π * gX))⁻¹ * (1 / 2) ≤ gaussianPDFReal 0 gX x := by
      intro x hx
      rw [gaussianPDFReal]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hxsq : (x - 0) ^ 2 ≤ (gX : ℝ) ^ 2 := by
        have h1 : -(gX : ℝ) ≤ x - 0 := by linarith [hx.1]
        have h2 : x - 0 ≤ 0 := by linarith [hx.2]
        nlinarith
      have hexp_arg : -1 / 2 ≤ -(x - 0) ^ 2 / (2 * gX) := by
        have h1 : -(gX : ℝ) ^ 2 / (2 * gX) ≤ -(x - 0) ^ 2 / (2 * gX) :=
          div_le_div_of_nonneg_right (neg_le_neg hxsq) (by positivity)
        have h2 : -(gX : ℝ) ^ 2 / (2 * gX) = -gX / 2 := by
          have : (gX : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr hgX.ne'
          field_simp
        rw [hgX_coe] at h1 h2 ⊢
        linarith
      have hexp1 : 1 / 2 ≤ Real.exp (-1 / 2 : ℝ) := by
        have := Real.add_one_le_exp (-1 / 2 : ℝ)
        linarith
      exact le_trans hexp1 (Real.exp_le_exp.mpr hexp_arg)
    have hint :
        ∫ _ in Set.Ioc (-(gX : ℝ)) 0, (√(2 * π * gX))⁻¹ * (1 / 2) ≤
          ∫ x in Set.Ioc (-(gX : ℝ)) 0, gaussianPDFReal 0 gX x :=
      setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
        (integrable_gaussianPDFReal _ _).integrableOn measurableSet_Ioc hpt
    refine le_trans ?_ hint
    rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioc,
      ENNReal.toReal_ofReal (by linarith [gX.coe_nonneg])]
    have hprod_sqrt : √(2 * π * gX) = √(2 * π) * √(gX : ℝ) :=
      Real.sqrt_mul (by positivity) (gX : ℝ)
    have hval : (0 - -(gX : ℝ)) * ((√(2 * π * gX))⁻¹ * (1 / 2)) =
        √(gX : ℝ) / √(2 * π) * (1 / 2) := by
      rw [hprod_sqrt, sub_neg_eq_add, zero_add]
      have hsq : (gX : ℝ) = √(gX : ℝ) * √(gX : ℝ) := (Real.mul_self_sqrt gX.coe_nonneg).symm
      have hne : √(gX : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hgX).ne'
      have hpi_ne : √(2 * π) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      nth_rw 1 [hsq]
      field_simp
    rw [hval]
    have hsqrt_lb : (1 / 150 : ℝ) ≤ √(gX : ℝ) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 150)]
      apply Real.sqrt_le_sqrt
      rw [hgX_coe]
      norm_num
    have hdiv : (1 / 150 : ℝ) / 3 ≤ √(gX : ℝ) / √(2 * π) :=
      div_le_div₀ (by positivity) hsqrt_lb (by positivity) hpi_lt3.le
    linarith
  linarith

end Gemini3Mo505921

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_505921.main) := Gemini3Mo505921.disproof
