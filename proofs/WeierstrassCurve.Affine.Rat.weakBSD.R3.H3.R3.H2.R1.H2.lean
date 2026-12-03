import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H3_R3_H2_R1
import Mathlib

/-!
# Quadratic Twist Rank Decomposition for Elliptic Curves over `ℚ`

We prove `OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H3_R3_H2_R1.H2`:
for any elliptic curve `E` over `ℚ`, any negative integer `d < 0`, and any quadratic number field
`K / ℚ` containing a square root `r` of `d`,
```
Module.rank ℤ (E.baseChange K).toAffine.Point =
  Module.rank ℤ E.toAffine.Point + Module.rank ℤ E^{(d)}.toAffine.Point
```
where `E^{(d)} = ⟨0, d * E.b₂ / 4, 0, d ^ 2 * E.b₄ / 2, d ^ 3 * E.b₆ / 4⟩`.
-/

namespace QuadraticTwistRankProof

open WeierstrassCurve

section VariableChangePoints

variable {F : Type*} [Field F] [DecidableEq F]

omit [DecidableEq F] in
private lemma equation_of_variableChange (C : VariableChange F) (W : WeierstrassCurve.Affine F)
    {x y : F} (h : W.Equation x y) :
    (C • W).toAffine.Equation ((C.u : F)⁻¹ ^ 2 * (x - C.r))
      ((C.u : F)⁻¹ ^ 3 * (y - C.s * (x - C.r) - C.t)) := by
  rw [Affine.equation_iff] at h ⊢
  change ((C.u : F)⁻¹ ^ 3 * (y - C.s * (x - C.r) - C.t)) ^ 2 +
      (C • (W : WeierstrassCurve F)).a₁ * ((C.u : F)⁻¹ ^ 2 * (x - C.r)) *
        ((C.u : F)⁻¹ ^ 3 * (y - C.s * (x - C.r) - C.t)) +
      (C • (W : WeierstrassCurve F)).a₃ * ((C.u : F)⁻¹ ^ 3 * (y - C.s * (x - C.r) - C.t)) =
    ((C.u : F)⁻¹ ^ 2 * (x - C.r)) ^ 3 +
      (C • (W : WeierstrassCurve F)).a₂ * ((C.u : F)⁻¹ ^ 2 * (x - C.r)) ^ 2 +
      (C • (W : WeierstrassCurve F)).a₄ * ((C.u : F)⁻¹ ^ 2 * (x - C.r)) +
      (C • (W : WeierstrassCurve F)).a₆
  simp only [WeierstrassCurve.variableChange_a₁, WeierstrassCurve.variableChange_a₂,
    WeierstrassCurve.variableChange_a₃, WeierstrassCurve.variableChange_a₄,
    WeierstrassCurve.variableChange_a₆, Units.val_inv_eq_inv_val]
  linear_combination (C.u : F)⁻¹ ^ 6 * h

omit [DecidableEq F] in
private lemma nonsingular_of_variableChange (C : VariableChange F) (W : WeierstrassCurve.Affine F)
    [W.IsElliptic] {x y : F} (h : W.Nonsingular x y) :
    (C • W).toAffine.Nonsingular ((C.u : F)⁻¹ ^ 2 * (x - C.r))
      ((C.u : F)⁻¹ ^ 3 * (y - C.s * (x - C.r) - C.t)) := by
  have hΔ : (C • W).toAffine.Δ ≠ 0 := by
    change (C • (W : WeierstrassCurve F)).Δ ≠ 0
    rw [WeierstrassCurve.variableChange_Δ]
    exact mul_ne_zero (pow_ne_zero 12 (Units.ne_zero _)) W.isUnit_Δ.ne_zero
  exact (Affine.equation_iff_nonsingular_of_Δ_ne_zero hΔ).mp
    (equation_of_variableChange C W h.1)

omit [DecidableEq F] in
private lemma negY_of_variableChange (C : VariableChange F) (W : WeierstrassCurve.Affine F)
    (x y : F) :
    (C • W).toAffine.negY ((C.u : F)⁻¹ ^ 2 * (x - C.r))
      ((C.u : F)⁻¹ ^ 3 * (y - C.s * (x - C.r) - C.t)) =
      (C.u : F)⁻¹ ^ 3 * (W.negY x y - C.s * (x - C.r) - C.t) := by
  unfold Affine.negY
  change -((C.u : F)⁻¹ ^ 3 * (y - C.s * (x - C.r) - C.t)) -
      (C • (W : WeierstrassCurve F)).a₁ * ((C.u : F)⁻¹ ^ 2 * (x - C.r)) -
      (C • (W : WeierstrassCurve F)).a₃ = _
  simp only [WeierstrassCurve.variableChange_a₁, WeierstrassCurve.variableChange_a₃,
    Units.val_inv_eq_inv_val]
  ring

private lemma slope_of_variableChange (C : VariableChange F) (W : WeierstrassCurve.Affine F)
    {x₁ y₁ x₂ y₂ : F} (h₁ : W.Equation x₁ y₁) (h₂ : W.Equation x₂ y₂)
    (hxy : ¬(x₁ = x₂ ∧ y₁ = W.negY x₂ y₂)) :
    (C • W).toAffine.slope ((C.u : F)⁻¹ ^ 2 * (x₁ - C.r)) ((C.u : F)⁻¹ ^ 2 * (x₂ - C.r))
      ((C.u : F)⁻¹ ^ 3 * (y₁ - C.s * (x₁ - C.r) - C.t))
      ((C.u : F)⁻¹ ^ 3 * (y₂ - C.s * (x₂ - C.r) - C.t)) =
      (C.u : F)⁻¹ * (W.slope x₁ x₂ y₁ y₂ - C.s) := by
  have hu : (C.u : F)⁻¹ ≠ 0 := inv_ne_zero C.u.ne_zero
  unfold Affine.slope
  by_cases hx : x₁ = x₂
  · have hy : y₁ ≠ W.negY x₂ y₂ := fun h ↦ hxy ⟨hx, h⟩
    have hx' : (C.u : F)⁻¹ ^ 2 * (x₁ - C.r) = (C.u : F)⁻¹ ^ 2 * (x₂ - C.r) := by rw [hx]
    have hy' : (C.u : F)⁻¹ ^ 3 * (y₁ - C.s * (x₁ - C.r) - C.t) ≠
        (C • W).toAffine.negY ((C.u : F)⁻¹ ^ 2 * (x₂ - C.r))
          ((C.u : F)⁻¹ ^ 3 * (y₂ - C.s * (x₂ - C.r) - C.t)) := by
      rw [negY_of_variableChange, hx]
      intro heq
      apply hy
      have h1 := mul_left_cancel₀ (pow_ne_zero 3 hu) heq
      linear_combination h1
    rw [if_pos hx, if_neg hy, if_pos hx', if_neg hy']
    subst hx
    have hy12 : y₁ = y₂ := by
      have he1 := (Affine.equation_iff x₁ y₁).mp h₁
      have he2 := (Affine.equation_iff x₁ y₂).mp h₂
      have hfac : (y₁ - y₂) * (y₁ - W.negY x₁ y₂) = 0 := by
        unfold Affine.negY; linear_combination he1 - he2
      rcases mul_eq_zero.mp hfac with h0 | h0
      · exact sub_eq_zero.mp h0
      · exact absurd (sub_eq_zero.mp h0) hy
    subst hy12
    have hden : y₁ - W.negY x₁ y₁ ≠ 0 := sub_ne_zero.mpr hy
    have hden1 : y₁ - W.negY x₁ y₁ = 2 * y₁ + W.a₁ * x₁ + W.a₃ := by unfold Affine.negY; ring
    have hden1' : 2 * y₁ + W.a₁ * x₁ + W.a₃ ≠ 0 := hden1 ▸ hden
    rw [negY_of_variableChange]
    have ha1 : (C • W).toAffine.a₁ = (C.u : F)⁻¹ * (W.a₁ + 2 * C.s) := by
      change (C • (W : WeierstrassCurve F)).a₁ = _
      rw [WeierstrassCurve.variableChange_a₁, Units.val_inv_eq_inv_val]
    have ha2 : (C • W).toAffine.a₂ = (C.u : F)⁻¹ ^ 2 * (W.a₂ - C.s * W.a₁ + 3 * C.r - C.s ^ 2) := by
      change (C • (W : WeierstrassCurve F)).a₂ = _
      rw [WeierstrassCurve.variableChange_a₂, Units.val_inv_eq_inv_val]
    have ha4 : (C • W).toAffine.a₄ = (C.u : F)⁻¹ ^ 4 * (W.a₄ - C.s * W.a₃ + 2 * C.r * W.a₂ -
        (C.t + C.r * C.s) * W.a₁ + 3 * C.r ^ 2 - 2 * C.s * C.t) := by
      change (C • (W : WeierstrassCurve F)).a₄ = _
      rw [WeierstrassCurve.variableChange_a₄, Units.val_inv_eq_inv_val]
    rw [ha1, ha2, ha4]
    have hden2' : (C.u : F)⁻¹ ^ 3 * (y₁ - C.s * (x₁ - C.r) - C.t) -
        (C.u : F)⁻¹ ^ 3 * (W.negY x₁ y₁ - C.s * (x₁ - C.r) - C.t) =
        (C.u : F)⁻¹ ^ 3 * (2 * y₁ + W.a₁ * x₁ + W.a₃) := by rw [← hden1]; ring
    rw [hden2', hden1]
    have hden3 : (C.u : F)⁻¹ ^ 3 * (2 * y₁ + W.a₁ * x₁ + W.a₃) ≠ 0 :=
      mul_ne_zero (pow_ne_zero 3 hu) hden1'
    rw [div_eq_iff hden3]
    have hsub : (3 * x₁ ^ 2 + 2 * W.a₂ * x₁ + W.a₄ - W.a₁ * y₁) / (2 * y₁ + W.a₁ * x₁ + W.a₃) - C.s =
        (3 * x₁ ^ 2 + 2 * W.a₂ * x₁ + W.a₄ - W.a₁ * y₁ - C.s * (2 * y₁ + W.a₁ * x₁ + W.a₃)) /
          (2 * y₁ + W.a₁ * x₁ + W.a₃) := by
      rw [eq_div_iff hden1', sub_mul, div_mul_cancel₀ _ hden1']
    rw [hsub]
    calc _ = (C.u : F)⁻¹ ^ 4 * (3 * x₁ ^ 2 + 2 * W.a₂ * x₁ + W.a₄ - W.a₁ * y₁ -
          C.s * (2 * y₁ + W.a₁ * x₁ + W.a₃)) := by ring
      _ = (C.u : F)⁻¹ * ((3 * x₁ ^ 2 + 2 * W.a₂ * x₁ + W.a₄ - W.a₁ * y₁ -
            C.s * (2 * y₁ + W.a₁ * x₁ + W.a₃)) / (2 * y₁ + W.a₁ * x₁ + W.a₃)) *
          ((C.u : F)⁻¹ ^ 3 * (2 * y₁ + W.a₁ * x₁ + W.a₃)) := by
            have hc : (C.u : F)⁻¹ * ((3 * x₁ ^ 2 + 2 * W.a₂ * x₁ + W.a₄ - W.a₁ * y₁ -
                C.s * (2 * y₁ + W.a₁ * x₁ + W.a₃)) / (2 * y₁ + W.a₁ * x₁ + W.a₃)) *
              ((C.u : F)⁻¹ ^ 3 * (2 * y₁ + W.a₁ * x₁ + W.a₃)) =
              (C.u : F)⁻¹ ^ 4 * (((3 * x₁ ^ 2 + 2 * W.a₂ * x₁ + W.a₄ - W.a₁ * y₁ -
                C.s * (2 * y₁ + W.a₁ * x₁ + W.a₃)) / (2 * y₁ + W.a₁ * x₁ + W.a₃)) *
                (2 * y₁ + W.a₁ * x₁ + W.a₃)) := by ring
            rw [hc, div_mul_cancel₀ _ hden1']
  · have hx' : (C.u : F)⁻¹ ^ 2 * (x₁ - C.r) ≠ (C.u : F)⁻¹ ^ 2 * (x₂ - C.r) := by
      intro heq
      apply hx
      have h1 := mul_left_cancel₀ (pow_ne_zero 2 hu) heq
      linear_combination h1
    rw [if_neg hx, if_neg hx']
    have h1 : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
    have h2 : (C.u : F)⁻¹ ^ 2 * (x₁ - C.r) - (C.u : F)⁻¹ ^ 2 * (x₂ - C.r) ≠ 0 :=
      sub_ne_zero.mpr hx'
    field_simp [h1, h2]
    ring

private def pointMapOfVariableChange (C : VariableChange F) (W : WeierstrassCurve.Affine F)
    [W.IsElliptic] : W.Point →+ (C • W).toAffine.Point where
  toFun
    | .zero => 0
    | .some x y h => .some _ _ (nonsingular_of_variableChange C W h)
  map_zero' := rfl
  map_add' P Q := by
    have hu : (C.u : F)⁻¹ ≠ 0 := inv_ne_zero C.u.ne_zero
    rcases P with _ | ⟨x₁, y₁, h₁⟩
    · rw [← Affine.Point.zero_def, zero_add]; exact (zero_add _).symm
    · rcases Q with _ | ⟨x₂, y₂, h₂⟩
      · rw [← Affine.Point.zero_def, add_zero]; exact (add_zero _).symm
      · by_cases hxy : x₁ = x₂ ∧ y₁ = W.negY x₂ y₂
        · have hxy' : (C.u : F)⁻¹ ^ 2 * (x₁ - C.r) = (C.u : F)⁻¹ ^ 2 * (x₂ - C.r) ∧
              (C.u : F)⁻¹ ^ 3 * (y₁ - C.s * (x₁ - C.r) - C.t) =
                (C • W).toAffine.negY ((C.u : F)⁻¹ ^ 2 * (x₂ - C.r))
                  ((C.u : F)⁻¹ ^ 3 * (y₂ - C.s * (x₂ - C.r) - C.t)) := by
            rw [negY_of_variableChange, hxy.1, hxy.2]; exact ⟨rfl, rfl⟩
          rw [Affine.Point.add_of_Y_eq hxy.1 hxy.2, Affine.Point.add_of_Y_eq hxy'.1 hxy'.2]
        · have hxy' : ¬((C.u : F)⁻¹ ^ 2 * (x₁ - C.r) = (C.u : F)⁻¹ ^ 2 * (x₂ - C.r) ∧
              (C.u : F)⁻¹ ^ 3 * (y₁ - C.s * (x₁ - C.r) - C.t) =
                (C • W).toAffine.negY ((C.u : F)⁻¹ ^ 2 * (x₂ - C.r))
                  ((C.u : F)⁻¹ ^ 3 * (y₂ - C.s * (x₂ - C.r) - C.t))) := by
            rintro ⟨hx, hy⟩
            have hx1 : x₁ = x₂ := by
              have h := mul_left_cancel₀ (pow_ne_zero 2 hu) hx; linear_combination h
            rw [negY_of_variableChange, hx1] at hy
            have hy1 : y₁ = W.negY x₂ y₂ := by
              have h := mul_left_cancel₀ (pow_ne_zero 3 hu) hy; linear_combination h
            exact hxy ⟨hx1, hy1⟩
          rw [Affine.Point.add_some hxy, Affine.Point.add_some hxy']
          simp only [Affine.Point.some.injEq]
          have ha1 : (C • W).toAffine.a₁ = (C.u : F)⁻¹ * (W.a₁ + 2 * C.s) := by
            change (C • (W : WeierstrassCurve F)).a₁ = _
            rw [WeierstrassCurve.variableChange_a₁, Units.val_inv_eq_inv_val]
          have ha2 : (C • W).toAffine.a₂ = (C.u : F)⁻¹ ^ 2 * (W.a₂ - C.s * W.a₁ + 3 * C.r - C.s ^ 2) := by
            change (C • (W : WeierstrassCurve F)).a₂ = _
            rw [WeierstrassCurve.variableChange_a₂, Units.val_inv_eq_inv_val]
          have ha3 : (C • W).toAffine.a₃ = (C.u : F)⁻¹ ^ 3 * (W.a₃ + C.r * W.a₁ + 2 * C.t) := by
            change (C • (W : WeierstrassCurve F)).a₃ = _
            rw [WeierstrassCurve.variableChange_a₃, Units.val_inv_eq_inv_val]
          refine ⟨?_, ?_⟩
          · rw [slope_of_variableChange C W h₁.1 h₂.1 hxy]
            unfold Affine.addX; rw [ha1, ha2]; ring
          · rw [slope_of_variableChange C W h₁.1 h₂.1 hxy]
            unfold Affine.addY Affine.negAddY Affine.addX Affine.negY
            rw [ha1, ha2, ha3]; ring

private lemma pointMapOfVariableChange_bijective (C : VariableChange F)
    (W : WeierstrassCurve.Affine F) [W.IsElliptic] :
    Function.Bijective (pointMapOfVariableChange C W) := by
  have hu : (C.u : F)⁻¹ ≠ 0 := inv_ne_zero C.u.ne_zero
  have hu' : (C.u : F) ≠ 0 := C.u.ne_zero
  constructor
  · intro P Q h
    cases P with
    | zero =>
      cases Q with
      | zero => rfl
      | some _ _ _ => simp [pointMapOfVariableChange] at h
    | some x₁ y₁ h₁ =>
      cases Q with
      | zero => simp [pointMapOfVariableChange] at h
      | some x₂ y₂ h₂ =>
        simp only [pointMapOfVariableChange, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
          Affine.Point.some.injEq] at h
        have hx : x₁ = x₂ := by
          have h' := mul_left_cancel₀ (pow_ne_zero 2 hu) h.1; linear_combination h'
        subst hx
        have hy : y₁ = y₂ := by
          have h' := mul_left_cancel₀ (pow_ne_zero 3 hu) h.2; linear_combination h'
        subst hy
        rfl
  · intro Q
    cases Q with
    | zero => exact ⟨0, rfl⟩
    | some x' y' h' =>
      let x : F := (C.u : F) ^ 2 * x' + C.r
      let y : F := (C.u : F) ^ 3 * y' + C.s * (C.u : F) ^ 2 * x' + C.t
      have hEq : W.Equation x y := by
        have h1 := equation_of_variableChange C⁻¹ (C • W).toAffine h'.1
        have hinv : (C⁻¹ • (C • W)).toAffine = W := by rw [inv_smul_smul]
        have hx : ((C⁻¹).u : F)⁻¹ ^ 2 * (x' - (C⁻¹).r) = x := by
          simp only [VariableChange.inv_def, x, Units.val_inv_eq_inv_val, inv_inv]
          field_simp [hu']; ring
        have hy : ((C⁻¹).u : F)⁻¹ ^ 3 * (y' - (C⁻¹).s * (x' - (C⁻¹).r) - (C⁻¹).t) = y := by
          simp only [VariableChange.inv_def, y, Units.val_inv_eq_inv_val, inv_inv]
          field_simp [hu']; ring
        rw [hx, hy] at h1
        exact hinv ▸ h1
      have hns : W.Nonsingular x y :=
        (Affine.equation_iff_nonsingular_of_Δ_ne_zero W.isUnit_Δ.ne_zero).mp hEq
      refine ⟨.some x y hns, ?_⟩
      simp only [pointMapOfVariableChange, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
        Affine.Point.some.injEq]
      refine ⟨?_, ?_⟩
      · simp only [x]; field_simp [hu']; ring
      · simp only [x, y]; field_simp [hu']; ring

private noncomputable def pointEquivOfVariableChange (C : VariableChange F)
    (W : WeierstrassCurve.Affine F) [W.IsElliptic] :
    W.Point ≃+ (C • W).toAffine.Point :=
  AddEquiv.ofBijective (pointMapOfVariableChange C W) (pointMapOfVariableChange_bijective C W)

end VariableChangePoints

section RankHelpers

private lemma rank_eq_of_two_isogeny {M N : Type} [AddCommGroup M] [AddCommGroup N]
    (f : M →+ N) (hker : ∀ x : M, f x = 0 → (2 : ℤ) • x = 0)
    (hsurj : ∀ y : N, ∃ x : M, f x = (2 : ℤ) • y) :
    Module.rank ℤ M = Module.rank ℤ N := by
  let fL : M →ₗ[ℤ] N := f.toIntLinearMap
  have hle₁ : Module.rank ℤ M ≤ Module.rank ℤ N := by
    rw [Module.rank_def]
    refine ciSup_le fun ⟨s, hs⟩ ↦ ?_
    have hs' : LinearIndependent ℤ (Subtype.val : s → M) := hs
    have hfs : LinearIndependent ℤ (fun x : s ↦ fL x.1) := by
      rw [linearIndependent_iff'] at hs' ⊢
      intro t g hg i hi
      have hmap : fL (∑ j ∈ t, g j • (j : M)) = 0 := by
        simpa only [map_sum, map_zsmul] using hg
      have h2 : (2 : ℤ) • (∑ j ∈ t, g j • (j : M)) = 0 := hker _ hmap
      have h2' : ∑ j ∈ t, ((2 : ℤ) * g j) • (j : M) = 0 := by
        rw [Finset.smul_sum] at h2
        simpa only [mul_zsmul] using h2
      have h2g : (2 : ℤ) * g i = 0 := hs' t (fun j ↦ (2 : ℤ) * g j) h2' i hi
      omega
    exact hfs.cardinal_le_rank
  have hle₂ : Module.rank ℤ N ≤ Module.rank ℤ M := by
    rw [Module.rank_def]
    refine ciSup_le fun ⟨s, hs⟩ ↦ ?_
    have hs' : LinearIndependent ℤ (Subtype.val : s → N) := hs
    choose lift hlift using fun y : s ↦ hsurj y.1
    have hli : LinearIndependent ℤ lift := by
      rw [linearIndependent_iff'] at hs' ⊢
      intro t g hg i hi
      have hmap := congrArg fL hg
      rw [map_sum, map_zero] at hmap
      have h2' : ∑ j ∈ t, ((2 : ℤ) * g j) • (j : N) = 0 := by
        convert hmap using 1
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [map_zsmul]
        change ((2 : ℤ) * g j) • j.1 = g j • f (lift j)
        rw [hlift j, mul_comm, mul_zsmul]
      have h2g : (2 : ℤ) * g i = 0 := hs' t (fun j ↦ (2 : ℤ) * g j) h2' i hi
      omega
    exact hli.cardinal_le_rank
  exact le_antisymm hle₁ hle₂

private lemma rank_congr_addEquiv {M N : Type} [AddCommGroup M] [AddCommGroup N]
    (e : M ≃+ N) : Module.rank ℤ M = Module.rank ℤ N :=
  e.toIntLinearEquiv.rank_eq

end RankHelpers

section QuadraticFieldInvolution

private lemma exists_quad_involution {d : ℤ} (hd : d < 0) {K : Type} [Field K]
    [Algebra ℚ K] (hdeg : Module.finrank ℚ K = 2) {r : K} (hr : r ^ 2 = (d : K)) :
    ∃ τ : K ≃ₐ[ℚ] K,
      τ r = -r ∧
      (∀ x : K, τ (τ x) = x) ∧
      (∀ x : K, τ x = x → ∃ q : ℚ, x = algebraMap ℚ K q) ∧
      (∀ x : K, τ x = -x → ∃ q : ℚ, x = algebraMap ℚ K q * r) := by
  have hr_not_rat : ∀ q : ℚ, r ≠ algebraMap ℚ K q := by
    intro q hq
    have h1 : algebraMap ℚ K (q ^ 2) = algebraMap ℚ K (d : ℚ) := by
      rw [map_pow, ← hq, hr, map_intCast]
    have h2 : q ^ 2 = (d : ℚ) := (algebraMap ℚ K).injective h1
    have h3 : (0 : ℚ) ≤ q ^ 2 := sq_nonneg q
    have h4 : (d : ℚ) < 0 := Int.cast_lt_zero.mpr hd
    linarith
  have hli : LinearIndependent ℚ ![1, r] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have h01 : g 0 • (1 : K) + g 1 • r = 0 := by
      simpa [Fin.sum_univ_two] using hg
    have hg1 : g 1 = 0 := by
      by_contra h1ne
      apply hr_not_rat (-g 0 / g 1)
      have hmul : (algebraMap ℚ K (g 1)) * r = -(algebraMap ℚ K (g 0)) := by
        rw [Algebra.smul_def, Algebra.smul_def, mul_one] at h01
        linear_combination h01
      have hg1K : algebraMap ℚ K (g 1) ≠ 0 :=
        map_ne_zero_of_mem_nonZeroDivisors _ (algebraMap ℚ K).injective (mem_nonZeroDivisors_of_ne_zero h1ne)
      rw [map_div₀, map_neg, eq_div_iff hg1K, mul_comm, hmul]
    have hg0 : g 0 = 0 := by
      rw [hg1, zero_smul, add_zero, Algebra.smul_def, mul_one] at h01
      exact (algebraMap ℚ K).injective (h01.trans (map_zero _).symm)
    intro i; fin_cases i
    · exact hg0
    · exact hg1
  have hspan : ⊤ ≤ Submodule.span ℚ (Set.range (![1, r] : Fin 2 → K)) := by
    have hfin : Module.finrank ℚ (Submodule.span ℚ (Set.range (![1, r] : Fin 2 → K))) =
        Module.finrank ℚ K := by
      rw [finrank_span_eq_card hli, Fintype.card_fin, hdeg]
    have _ : FiniteDimensional ℚ K := Module.finite_of_finrank_pos (by omega)
    exact (Submodule.eq_top_of_finrank_eq hfin).ge
  let b : Module.Basis (Fin 2) ℚ K := Module.Basis.mk hli hspan
  have hb0 : b 0 = 1 := by simp [b]
  have hb1 : b 1 = r := by simp [b]
  have hdecomp : ∀ x : K, x = algebraMap ℚ K (b.repr x 0) + algebraMap ℚ K (b.repr x 1) * r := by
    intro x
    have hx := (b.sum_repr x).symm
    rw [Fin.sum_univ_two, hb0, hb1, Algebra.smul_def, Algebra.smul_def, mul_one] at hx
    exact hx
  have hcoords : ∀ a c : ℚ,
      b.repr (algebraMap ℚ K a + algebraMap ℚ K c * r) 0 = a ∧
      b.repr (algebraMap ℚ K a + algebraMap ℚ K c * r) 1 = c := by
    intro a c
    have heq : algebraMap ℚ K a + algebraMap ℚ K c * r = a • b 0 + c • b 1 := by
      rw [hb0, hb1, Algebra.smul_def, Algebra.smul_def, mul_one]
    rw [heq, map_add, map_smul, map_smul]
    simp [Module.Basis.repr_self]
  let f : K → K := fun x ↦ algebraMap ℚ K (b.repr x 0) - algebraMap ℚ K (b.repr x 1) * r
  have hf_ab : ∀ a c : ℚ,
      f (algebraMap ℚ K a + algebraMap ℚ K c * r) = algebraMap ℚ K a - algebraMap ℚ K c * r := by
    intro a c
    dsimp only [f]
    rw [(hcoords a c).1, (hcoords a c).2]
  have hf_inv : ∀ x : K, f (f x) = x := by
    intro x
    have hx := hdecomp x
    set a := b.repr x 0
    set c := b.repr x 1
    have h1 : f x = algebraMap ℚ K a + algebraMap ℚ K (-c) * r := by
      dsimp only [f, a, c]; rw [map_neg]; ring
    rw [h1, hf_ab, map_neg, hx]; ring
  have hf_mul : ∀ x y : K, f (x * y) = f x * f y := by
    intro x y
    set a₁ := b.repr x 0; set c₁ := b.repr x 1
    set a₂ := b.repr y 0; set c₂ := b.repr y 1
    have hx : x = algebraMap ℚ K a₁ + algebraMap ℚ K c₁ * r := hdecomp x
    have hy : y = algebraMap ℚ K a₂ + algebraMap ℚ K c₂ * r := hdecomp y
    have hprod : x * y = algebraMap ℚ K (a₁ * a₂ + c₁ * c₂ * (d : ℚ)) +
        algebraMap ℚ K (a₁ * c₂ + c₁ * a₂) * r := by
      rw [hx, hy, map_add, map_add, map_mul, map_mul, map_mul, map_mul, map_mul, map_intCast]
      linear_combination algebraMap ℚ K c₁ * algebraMap ℚ K c₂ * hr
    rw [hprod, hf_ab]
    have hfx : f x = algebraMap ℚ K a₁ - algebraMap ℚ K c₁ * r := rfl
    have hfy : f y = algebraMap ℚ K a₂ - algebraMap ℚ K c₂ * r := rfl
    rw [hfx, hfy, map_add, map_add, map_mul, map_mul, map_mul, map_mul, map_mul, map_intCast]
    linear_combination -(algebraMap ℚ K c₁ * algebraMap ℚ K c₂ * hr)
  let τ : K ≃ₐ[ℚ] K :=
    { toFun := f
      invFun := f
      left_inv := hf_inv
      right_inv := hf_inv
      map_mul' := hf_mul
      map_add' := fun x y ↦ by
        dsimp only [f]
        rw [map_add, Finsupp.add_apply, Finsupp.add_apply, map_add, map_add]; ring
      commutes' := fun q ↦ by
        have hq : algebraMap ℚ K q = algebraMap ℚ K q + algebraMap ℚ K 0 * r := by simp
        conv_lhs => rw [hq]
        rw [hf_ab]; simp }
  refine ⟨τ, ?_, hf_inv, ?_, ?_⟩
  · have hr' : r = algebraMap ℚ K 0 + algebraMap ℚ K 1 * r := by simp
    change f r = -r
    conv_lhs => rw [hr']
    rw [hf_ab]; simp
  · intro x hx
    have h1 := hdecomp x
    have h2 : algebraMap ℚ K (b.repr x 0) - algebraMap ℚ K (b.repr x 1) * r =
        algebraMap ℚ K (b.repr x 0) + algebraMap ℚ K (b.repr x 1) * r := by
      calc _ = f x := rfl
        _ = x := hx
        _ = _ := h1
    have h2b : algebraMap ℚ K (2 * b.repr x 1) * r = 0 := by
      rw [map_mul, map_ofNat]; linear_combination -h2
    have hr0 : r ≠ 0 := fun h0 ↦ hr_not_rat 0 (by rw [h0, map_zero])
    have hb1_0 : b.repr x 1 = 0 := by
      have h0 := (mul_eq_zero.mp h2b).resolve_right hr0
      have h0' : 2 * b.repr x 1 = 0 := (algebraMap ℚ K).injective (h0.trans (map_zero _).symm)
      linarith
    refine ⟨b.repr x 0, ?_⟩
    conv_lhs => rw [h1]
    rw [hb1_0, RingHom.map_zero, zero_mul, add_zero]
  · intro x hx
    have h1 := hdecomp x
    have h2 : algebraMap ℚ K (b.repr x 0) - algebraMap ℚ K (b.repr x 1) * r =
        -(algebraMap ℚ K (b.repr x 0) + algebraMap ℚ K (b.repr x 1) * r) := by
      calc _ = f x := rfl
        _ = -x := hx
        _ = _ := by rw [← h1]
    have h2a : algebraMap ℚ K (2 * b.repr x 0) = 0 := by
      rw [map_mul, map_ofNat]; linear_combination h2
    have hb0_0 : b.repr x 0 = 0 := by
      have h0' : 2 * b.repr x 0 = 0 := (algebraMap ℚ K).injective (h2a.trans (map_zero _).symm)
      linarith
    refine ⟨b.repr x 1, ?_⟩
    conv_lhs => rw [h1]
    rw [hb0_0, RingHom.map_zero, zero_add]

end QuadraticFieldInvolution

theorem main_H2 : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H3_R3_H2_R1.H2 := by
  intro E _ d K _ _ _ hd hdeg ⟨r, hr⟩
  have hd_ne : (d : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hd.ne
  have hdK_ne : (d : K) ≠ 0 := Int.cast_ne_zero.mpr hd.ne
  have hr_ne : r ≠ 0 := fun h0 ↦ hdK_ne (by rw [← hr, h0]; norm_num)
  -- Step 1: Complete the square in `y` to reach `E₀ : y² = x³ + (b₂/4)x² + (b₄/2)x + b₆/4`.
  let C : VariableChange ℚ := ⟨1, 0, -E.a₁ / 2, -E.a₃ / 2⟩
  let E₀ : WeierstrassCurve ℚ := ⟨0, E.b₂ / 4, 0, E.b₄ / 2, E.b₆ / 4⟩
  let D : WeierstrassCurve ℚ := ⟨0, (d : ℚ) * E.b₂ / 4, 0, (d : ℚ) ^ 2 * E.b₄ / 2, (d : ℚ) ^ 3 * E.b₆ / 4⟩
  have hCE : C • E = E₀ := by
    have ha1 : (C • E).a₁ = E₀.a₁ := by
      rw [WeierstrassCurve.variableChange_a₁]; simp [C, E₀]; ring
    have ha2 : (C • E).a₂ = E₀.a₂ := by
      rw [WeierstrassCurve.variableChange_a₂]; simp [C, E₀, WeierstrassCurve.b₂]; ring
    have ha3 : (C • E).a₃ = E₀.a₃ := by
      rw [WeierstrassCurve.variableChange_a₃]; simp [C, E₀]; ring
    have ha4 : (C • E).a₄ = E₀.a₄ := by
      rw [WeierstrassCurve.variableChange_a₄]; simp [C, E₀, WeierstrassCurve.b₄]; ring
    have ha6 : (C • E).a₆ = E₀.a₆ := by
      rw [WeierstrassCurve.variableChange_a₆]; simp [C, E₀, WeierstrassCurve.b₆]; ring
    cases h1 : C • E
    rw [h1] at ha1 ha2 ha3 ha4 ha6
    dsimp only [E₀] at ha1 ha2 ha3 ha4 ha6 ⊢
    subst ha1; subst ha2; subst ha3; subst ha4; subst ha6; rfl
  have hE₀_ell : E₀.IsElliptic := by
    rw [← hCE, WeierstrassCurve.isElliptic_iff, WeierstrassCurve.variableChange_Δ]
    simp only [C, Units.val_one, inv_one, one_pow, one_mul]
    exact E.isUnit_Δ
  have hD_ell : D.IsElliptic :=
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H3_R3.twist_isElliptic E d hd.ne
  have _ : E₀.IsElliptic := hE₀_ell
  have _ : D.IsElliptic := hD_ell
  have hEK_ell : (E.baseChange K).IsElliptic := by
    rw [WeierstrassCurve.isElliptic_iff, WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ]
    exact E.isUnit_Δ.map _
  have hE₀K_ell : (E₀.baseChange K).IsElliptic := by
    rw [WeierstrassCurve.isElliptic_iff, WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ]
    exact E₀.isUnit_Δ.map _
  have hDK_ell : (D.baseChange K).IsElliptic := by
    rw [WeierstrassCurve.isElliptic_iff, WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ]
    exact D.isUnit_Δ.map _
  have _ : (E.baseChange K).IsElliptic := hEK_ell
  have _ : (E₀.baseChange K).IsElliptic := hE₀K_ell
  have _ : (D.baseChange K).IsElliptic := hDK_ell
  -- Reduce the rank identity from `E` to `E₀`.
  have hrank_E : Module.rank ℤ E.toAffine.Point = Module.rank ℤ E₀.toAffine.Point := by
    have e := pointEquivOfVariableChange C E.toAffine
    rw [show (C • E.toAffine).toAffine = E₀.toAffine from congrArg WeierstrassCurve.toAffine hCE] at e
    exact rank_congr_addEquiv e
  have hrank_EK : Module.rank ℤ (E.baseChange K).toAffine.Point =
      Module.rank ℤ (E₀.baseChange K).toAffine.Point := by
    have hCK : (C.map (algebraMap ℚ K)) • (E.baseChange K) = E₀.baseChange K := by
      change (C.map (algebraMap ℚ K)) • (E.map (algebraMap ℚ K)) = E₀.map (algebraMap ℚ K)
      rw [WeierstrassCurve.map_variableChange, hCE]
    have e := pointEquivOfVariableChange (C.map (algebraMap ℚ K)) (E.baseChange K).toAffine
    rw [show ((C.map (algebraMap ℚ K)) • (E.baseChange K).toAffine).toAffine =
        (E₀.baseChange K).toAffine from congrArg WeierstrassCurve.toAffine hCK] at e
    exact rank_congr_addEquiv e
  rw [hrank_E, hrank_EK]
  -- Step 2: Construct the quadratic involution `τ : K ≃ₐ[ℚ] K` and point involution `σHom`.
  obtain ⟨τ, hτr, hτinv, hτfix, hτneg⟩ := exists_quad_involution hd hdeg hr
  let castCurve : ∀ {F : Type} [Field F] [DecidableEq F] {W₁ W₂ : WeierstrassCurve.Affine F},
      W₁ = W₂ → W₁.Point ≃+ W₂.Point :=
    fun h ↦ by subst h; exact AddEquiv.refl _
  let σHom : (E₀.baseChange K).toAffine.Point →+ (E₀.baseChange K).toAffine.Point :=
    Affine.Point.map (W' := E₀.toAffine) τ.toAlgHom
  have hσ_zero : σHom 0 = 0 := map_zero _
  have hσ_some : ∀ (x y : K) (h : (E₀.baseChange K).toAffine.Nonsingular x y),
      ∃ h' : (E₀.baseChange K).toAffine.Nonsingular (τ x) (τ y),
        σHom (Affine.Point.some x y h) = Affine.Point.some (τ x) (τ y) h' := by
    intro x y h
    exact ⟨(E₀.toAffine.baseChange_nonsingular τ.toAlgHom.injective x y).mpr h, rfl⟩
  have hσ_inv : ∀ P : (E₀.baseChange K).toAffine.Point, σHom (σHom P) = P := by
    intro P
    cases P with
    | zero => rw [← Affine.Point.zero_def, hσ_zero, hσ_zero]
    | some x y h =>
      obtain ⟨h1, hs1⟩ := hσ_some x y h
      obtain ⟨h2, hs2⟩ := hσ_some (τ x) (τ y) h1
      rw [hs1, hs2]
      simp only [Affine.Point.some.injEq]
      exact ⟨hτinv x, hτinv y⟩
  -- Step 3: Base-change hom `ιP : E₀(ℚ) →+ E₀(K)` and twist hom `ιM : D(ℚ) →+ E₀(K)`.
  have hE₀_id : E₀.toAffine = (E₀.baseChange ℚ).toAffine :=
    (congrArg WeierstrassCurve.toAffine (WeierstrassCurve.map_id E₀)).symm
  have hD_id : D.toAffine = (D.baseChange ℚ).toAffine :=
    (congrArg WeierstrassCurve.toAffine (WeierstrassCurve.map_id D)).symm
  let ιP : E₀.toAffine.Point →+ (E₀.baseChange K).toAffine.Point :=
    (Affine.Point.map (W' := E₀.toAffine) (Algebra.ofId ℚ K)).comp (castCurve hE₀_id).toAddMonoidHom
  have hιP_some : ∀ (x y : ℚ) (h : E₀.toAffine.Nonsingular x y),
      ∃ h' : (E₀.baseChange K).toAffine.Nonsingular (algebraMap ℚ K x) (algebraMap ℚ K y),
        ιP (Affine.Point.some x y h) = Affine.Point.some (algebraMap ℚ K x) (algebraMap ℚ K y) h' := by
    intro x y h
    have hcast : ∀ {W₁ W₂ : WeierstrassCurve.Affine ℚ} (heq : W₁ = W₂) (a b : ℚ)
        (ha : W₁.Nonsingular a b),
        castCurve heq (Affine.Point.some a b ha) = Affine.Point.some a b (heq ▸ ha) := by
      intro W₁ W₂ heq a b ha; subst heq; rfl
    refine ⟨(E₀.toAffine.baseChange_nonsingular (Algebra.ofId ℚ K).injective x y).mpr (hE₀_id ▸ h), ?_⟩
    change Affine.Point.map (W' := E₀.toAffine) (Algebra.ofId ℚ K)
      (castCurve hE₀_id (Affine.Point.some x y h)) = _
    rw [hcast hE₀_id x y h]; rfl
  have hιP_inj : Function.Injective ιP := by
    intro P Q hPQ
    cases P with
    | zero =>
      cases Q with
      | zero => rfl
      | some x₂ y₂ h₂ =>
        obtain ⟨_, h2⟩ := hιP_some x₂ y₂ h₂
        rw [← Affine.Point.zero_def, map_zero, h2] at hPQ
        exact nomatch hPQ
    | some x₁ y₁ h₁ =>
      cases Q with
      | zero =>
        obtain ⟨_, h1⟩ := hιP_some x₁ y₁ h₁
        rw [← Affine.Point.zero_def, map_zero, h1] at hPQ
        exact nomatch hPQ
      | some x₂ y₂ h₂ =>
        obtain ⟨_, h1⟩ := hιP_some x₁ y₁ h₁
        obtain ⟨_, h2⟩ := hιP_some x₂ y₂ h₂
        rw [h1, h2, Affine.Point.some.injEq] at hPQ
        have hx := (algebraMap ℚ K).injective hPQ.1
        have hy := (algebraMap ℚ K).injective hPQ.2
        subst hx; subst hy; rfl
  let T : VariableChange K := ⟨Units.mk0 r hr_ne, 0, 0, 0⟩
  have hTD : T • (D.baseChange K) = E₀.baseChange K := by
    have hr2 : r ^ 2 = algebraMap ℚ K (d : ℚ) := by rw [hr, map_intCast]
    have ha1 : (T • (D.baseChange K)).a₁ = (E₀.baseChange K).a₁ := by
      rw [WeierstrassCurve.variableChange_a₁]; simp [T, D, E₀, WeierstrassCurve.baseChange]
    have ha2 : (T • (D.baseChange K)).a₂ = (E₀.baseChange K).a₂ := by
      rw [WeierstrassCurve.variableChange_a₂]
      simp only [T, D, E₀, WeierstrassCurve.baseChange, WeierstrassCurve.map,
        Units.val_inv_eq_inv_val, Units.val_mk0, zero_mul, sub_zero, mul_zero, add_zero, zero_pow,
        Ne, OfNat.ofNat_ne_zero, not_false_eq_true, map_div₀, map_mul, map_ofNat]
      rw [← hr2]; field_simp [hr_ne]
    have ha3 : (T • (D.baseChange K)).a₃ = (E₀.baseChange K).a₃ := by
      rw [WeierstrassCurve.variableChange_a₃]; simp [T, D, E₀, WeierstrassCurve.baseChange]
    have ha4 : (T • (D.baseChange K)).a₄ = (E₀.baseChange K).a₄ := by
      rw [WeierstrassCurve.variableChange_a₄]
      simp only [T, D, E₀, WeierstrassCurve.baseChange, WeierstrassCurve.map,
        Units.val_inv_eq_inv_val, Units.val_mk0, zero_mul, sub_zero, mul_zero, add_zero, zero_pow,
        Ne, OfNat.ofNat_ne_zero, not_false_eq_true, map_div₀, map_mul, map_pow, map_ofNat]
      rw [← hr2]; field_simp [hr_ne]
    have ha6 : (T • (D.baseChange K)).a₆ = (E₀.baseChange K).a₆ := by
      rw [WeierstrassCurve.variableChange_a₆]
      simp only [T, D, E₀, WeierstrassCurve.baseChange, WeierstrassCurve.map,
        Units.val_inv_eq_inv_val, Units.val_mk0, zero_mul, sub_zero, mul_zero, add_zero, zero_pow,
        Ne, OfNat.ofNat_ne_zero, not_false_eq_true, map_div₀, map_mul, map_pow, map_ofNat]
      rw [← hr2]; field_simp [hr_ne]
    cases h1 : T • (D.baseChange K)
    cases h2 : E₀.baseChange K
    rw [h1, h2] at ha1 ha2 ha3 ha4 ha6
    dsimp only at ha1 ha2 ha3 ha4 ha6
    subst ha1; subst ha2; subst ha3; subst ha4; subst ha6; rfl
  let eTwist : (D.baseChange K).toAffine.Point ≃+ (E₀.baseChange K).toAffine.Point :=
    (pointEquivOfVariableChange T (D.baseChange K).toAffine).trans
      (castCurve (congrArg WeierstrassCurve.toAffine hTD))
  let ιD : D.toAffine.Point →+ (D.baseChange K).toAffine.Point :=
    (Affine.Point.map (W' := D.toAffine) (Algebra.ofId ℚ K)).comp (castCurve hD_id).toAddMonoidHom
  let ιM : D.toAffine.Point →+ (E₀.baseChange K).toAffine.Point :=
    eTwist.toAddMonoidHom.comp ιD
  have hιD_some : ∀ (x y : ℚ) (h : D.toAffine.Nonsingular x y),
      ∃ h' : (D.baseChange K).toAffine.Nonsingular (algebraMap ℚ K x) (algebraMap ℚ K y),
        ιD (Affine.Point.some x y h) = Affine.Point.some (algebraMap ℚ K x) (algebraMap ℚ K y) h' := by
    intro x y h
    have hcast : ∀ {W₁ W₂ : WeierstrassCurve.Affine ℚ} (heq : W₁ = W₂) (a b : ℚ)
        (ha : W₁.Nonsingular a b),
        castCurve heq (Affine.Point.some a b ha) = Affine.Point.some a b (heq ▸ ha) := by
      intro W₁ W₂ heq a b ha; subst heq; rfl
    refine ⟨(D.toAffine.baseChange_nonsingular (Algebra.ofId ℚ K).injective x y).mpr (hD_id ▸ h), ?_⟩
    change Affine.Point.map (W' := D.toAffine) (Algebra.ofId ℚ K)
      (castCurve hD_id (Affine.Point.some x y h)) = _
    rw [hcast hD_id x y h]; rfl
  have hιM_inj : Function.Injective ιM := by
    refine eTwist.injective.comp fun P Q hPQ ↦ ?_
    cases P with
    | zero =>
      cases Q with
      | zero => rfl
      | some x₂ y₂ h₂ =>
        obtain ⟨_, h2⟩ := hιD_some x₂ y₂ h₂
        rw [← Affine.Point.zero_def, map_zero, h2] at hPQ
        exact nomatch hPQ
    | some x₁ y₁ h₁ =>
      cases Q with
      | zero =>
        obtain ⟨_, h1⟩ := hιD_some x₁ y₁ h₁
        rw [← Affine.Point.zero_def, map_zero, h1] at hPQ
        exact nomatch hPQ
      | some x₂ y₂ h₂ =>
        obtain ⟨_, h1⟩ := hιD_some x₁ y₁ h₁
        obtain ⟨_, h2⟩ := hιD_some x₂ y₂ h₂
        rw [h1, h2, Affine.Point.some.injEq] at hPQ
        have hx := (algebraMap ℚ K).injective hPQ.1
        have hy := (algebraMap ℚ K).injective hPQ.2
        subst hx; subst hy; rfl
  have hιM_some : ∀ (x y : ℚ) (h : D.toAffine.Nonsingular x y),
      ∃ h' : (E₀.baseChange K).toAffine.Nonsingular
          (r⁻¹ ^ 2 * algebraMap ℚ K x) (r⁻¹ ^ 3 * algebraMap ℚ K y),
        ιM (Affine.Point.some x y h) = Affine.Point.some _ _ h' := by
    intro x y h
    obtain ⟨hD', hιD⟩ := hιD_some x y h
    have hns1 : (T • (D.baseChange K).toAffine).toAffine.Nonsingular
        ((T.u : K)⁻¹ ^ 2 * (algebraMap ℚ K x - T.r))
        ((T.u : K)⁻¹ ^ 3 * (algebraMap ℚ K y - T.s * (algebraMap ℚ K x - T.r) - T.t)) :=
      nonsingular_of_variableChange T (D.baseChange K).toAffine hD'
    have hcast : ∀ {W₁ W₂ : WeierstrassCurve.Affine K} (heq : W₁ = W₂) (a b : K)
        (ha : W₁.Nonsingular a b),
        castCurve heq (Affine.Point.some a b ha) = Affine.Point.some a b (heq ▸ ha) := by
      intro W₁ W₂ heq a b ha; subst heq; rfl
    have hval : ιM (Affine.Point.some x y h) =
        Affine.Point.some _ _ ((congrArg WeierstrassCurve.toAffine hTD) ▸ hns1) := by
      change castCurve (congrArg WeierstrassCurve.toAffine hTD)
        (pointMapOfVariableChange T (D.baseChange K).toAffine (ιD (Affine.Point.some x y h))) = _
      rw [hιD]
      exact hcast (congrArg WeierstrassCurve.toAffine hTD) _ _ hns1
    have hx_eq : (T.u : K)⁻¹ ^ 2 * (algebraMap ℚ K x - T.r) = r⁻¹ ^ 2 * algebraMap ℚ K x := by
      simp [T]
    have hy_eq : (T.u : K)⁻¹ ^ 3 * (algebraMap ℚ K y - T.s * (algebraMap ℚ K x - T.r) - T.t) =
        r⁻¹ ^ 3 * algebraMap ℚ K y := by
      simp [T]
    have hns2 : (E₀.baseChange K).toAffine.Nonsingular
        (r⁻¹ ^ 2 * algebraMap ℚ K x) (r⁻¹ ^ 3 * algebraMap ℚ K y) := by
      rw [← hx_eq, ← hy_eq]; exact (congrArg WeierstrassCurve.toAffine hTD) ▸ hns1
    refine ⟨hns2, ?_⟩
    rw [hval]
    simp only [Affine.Point.some.injEq]
    exact ⟨hx_eq, hy_eq⟩
  -- Step 4: Action of `σHom` on `ιP` and `ιM`.
  have hE₀K_negY : ∀ x y : K, (E₀.baseChange K).toAffine.negY x y = -y := fun x y ↦ by
    unfold Affine.negY; simp [E₀, WeierstrassCurve.baseChange]
  have hσ_ιP : ∀ P : E₀.toAffine.Point, σHom (ιP P) = ιP P := by
    intro P
    cases P with
    | zero => rw [← Affine.Point.zero_def, map_zero, hσ_zero]
    | some x y h =>
      obtain ⟨h1, hι⟩ := hιP_some x y h
      obtain ⟨h2, hs⟩ := hσ_some (algebraMap ℚ K x) (algebraMap ℚ K y) h1
      rw [hι, hs]
      simp only [Affine.Point.some.injEq]
      exact ⟨τ.commutes x, τ.commutes y⟩
  have hσ_ιM : ∀ P : D.toAffine.Point, σHom (ιM P) = -(ιM P) := by
    intro P
    cases P with
    | zero => rw [← Affine.Point.zero_def, map_zero, hσ_zero, neg_zero]
    | some x y h =>
      obtain ⟨h1, hι⟩ := hιM_some x y h
      obtain ⟨h2, hσ⟩ := hσ_some (r⁻¹ ^ 2 * algebraMap ℚ K x) (r⁻¹ ^ 3 * algebraMap ℚ K y) h1
      rw [hι, hσ, Affine.Point.neg_some]
      simp only [Affine.Point.some.injEq, hE₀K_negY]
      refine ⟨?_, ?_⟩
      · rw [map_mul, map_pow, map_inv₀, hτr, τ.commutes x]; ring
      · rw [map_mul, map_pow, map_inv₀, hτr, τ.commutes y]; ring
  -- Step 5: Characterize fixed and anti-fixed points of `σHom`.
  have hfix_mem : ∀ Q : (E₀.baseChange K).toAffine.Point, σHom Q = Q → ∃ P, ιP P = Q := by
    intro Q hQ
    cases Q with
    | zero => exact ⟨0, map_zero _⟩
    | some x y h =>
      obtain ⟨h', hσ⟩ := hσ_some x y h
      rw [hσ, Affine.Point.some.injEq] at hQ
      obtain ⟨x₀, hx₀⟩ := hτfix x hQ.1
      obtain ⟨y₀, hy₀⟩ := hτfix y hQ.2
      have hns0 : E₀.toAffine.Nonsingular x₀ y₀ := by
        have hns' : (E₀.baseChange ℚ).toAffine.Nonsingular x₀ y₀ :=
          (E₀.toAffine.baseChange_nonsingular (Algebra.ofId ℚ K).injective x₀ y₀).mp (by
            change (E₀.baseChange K).toAffine.Nonsingular (algebraMap ℚ K x₀) (algebraMap ℚ K y₀)
            rwa [← hx₀, ← hy₀])
        exact hE₀_id.symm ▸ hns'
      obtain ⟨h1, hι⟩ := hιP_some x₀ y₀ hns0
      refine ⟨Affine.Point.some x₀ y₀ hns0, ?_⟩
      rw [hι]
      simp only [Affine.Point.some.injEq]
      exact ⟨hx₀.symm, hy₀.symm⟩
  have hneg_mem : ∀ Q : (E₀.baseChange K).toAffine.Point, σHom Q = -Q → ∃ P, ιM P = Q := by
    intro Q hQ
    cases Q with
    | zero => exact ⟨0, map_zero _⟩
    | some x y h =>
      obtain ⟨h', hσ⟩ := hσ_some x y h
      rw [hσ, Affine.Point.neg_some, Affine.Point.some.injEq, hE₀K_negY] at hQ
      obtain ⟨x₀, hx₀⟩ := hτfix x hQ.1
      obtain ⟨y₀, hy₀⟩ := hτneg y hQ.2
      let xD : ℚ := (d : ℚ) * x₀
      let yD : ℚ := (d : ℚ) ^ 2 * y₀
      have hxD_K : r⁻¹ ^ 2 * algebraMap ℚ K xD = x := by
        dsimp only [xD]; rw [hx₀, map_mul, map_intCast, ← hr]; field_simp [hr_ne]
      have hyD_K : r⁻¹ ^ 3 * algebraMap ℚ K yD = y := by
        dsimp only [yD]; rw [hy₀, map_mul, map_pow, map_intCast, ← hr]; field_simp [hr_ne]
      have hEqD_K : (D.baseChange K).toAffine.Equation (algebraMap ℚ K xD) (algebraMap ℚ K yD) := by
        have hEqE := h.1
        rw [Affine.equation_iff] at hEqE ⊢
        simp only [D, E₀, WeierstrassCurve.baseChange, WeierstrassCurve.map, map_zero, zero_mul,
          add_zero, map_div₀, map_mul, map_pow, map_intCast, map_ofNat] at hEqE ⊢
        rw [hx₀, hy₀] at hEqE
        dsimp only [xD, yD]
        simp only [map_mul, map_pow, map_intCast]
        have hr2 : r ^ 2 = (d : K) := hr
        calc ((d : K) ^ 2 * algebraMap ℚ K y₀) ^ 2
            = (d : K) ^ 3 * ((algebraMap ℚ K y₀ * r) ^ 2) := by
              linear_combination (d : K) ^ 3 * (algebraMap ℚ K y₀) ^ 2 * (-hr2)
          _ = (d : K) ^ 3 * (algebraMap ℚ K x₀ ^ 3 +
              algebraMap ℚ K E.b₂ / 4 * algebraMap ℚ K x₀ ^ 2 +
              algebraMap ℚ K E.b₄ / 2 * algebraMap ℚ K x₀ +
              algebraMap ℚ K E.b₆ / 4) := by rw [hEqE]
          _ = _ := by ring
      have hEqD : D.toAffine.Equation xD yD := by
        have h' : (D.baseChange ℚ).toAffine.Equation xD yD :=
          (D.toAffine.baseChange_equation (Algebra.ofId ℚ K).injective xD yD).mp hEqD_K
        exact hD_id.symm ▸ h'
      have hnsD : D.toAffine.Nonsingular xD yD :=
        (Affine.equation_iff_nonsingular_of_Δ_ne_zero D.isUnit_Δ.ne_zero).mp hEqD
      obtain ⟨h1, hι⟩ := hιM_some xD yD hnsD
      refine ⟨Affine.Point.some xD yD hnsD, ?_⟩
      rw [hι]
      simp only [Affine.Point.some.injEq]
      exact ⟨hxD_K, hyD_K⟩
  -- Step 6: Combine `ιP` and `ιM` into a 2-isogeny `E₀(ℚ) × D(ℚ) →+ E₀(K)` and equate ranks!
  let Φ : E₀.toAffine.Point × D.toAffine.Point →+ (E₀.baseChange K).toAffine.Point :=
    ιP.coprod ιM
  have hker : ∀ x : E₀.toAffine.Point × D.toAffine.Point, Φ x = 0 → (2 : ℤ) • x = 0 := by
    rintro ⟨a, b⟩ hab
    have hsum : ιP a + ιM b = 0 := hab
    have hdiff : ιP a - ιM b = 0 := by
      have h := congrArg σHom hsum
      rw [map_add, hσ_ιP, hσ_ιM, map_zero, ← sub_eq_add_neg] at h
      exact h
    have h2a : (2 : ℤ) • a = 0 := by
      apply hιP_inj
      rw [map_zsmul, map_zero, two_zsmul]
      have : ιP a + ιP a = (ιP a + ιM b) + (ιP a - ιM b) := by abel
      rw [this, hsum, hdiff, add_zero]
    have h2b : (2 : ℤ) • b = 0 := by
      apply hιM_inj
      rw [map_zsmul, map_zero, two_zsmul]
      have : ιM b + ιM b = (ιP a + ιM b) - (ιP a - ιM b) := by abel
      rw [this, hsum, hdiff, sub_zero]
    exact Prod.ext h2a h2b
  have hsurj : ∀ Q : (E₀.baseChange K).toAffine.Point,
      ∃ x : E₀.toAffine.Point × D.toAffine.Point, Φ x = (2 : ℤ) • Q := by
    intro Q
    have hQ1 : σHom (Q + σHom Q) = Q + σHom Q := by
      rw [map_add, hσ_inv, add_comm]
    have hQ2 : σHom (Q - σHom Q) = -(Q - σHom Q) := by
      rw [map_sub, hσ_inv, neg_sub]
    obtain ⟨a, ha⟩ := hfix_mem (Q + σHom Q) hQ1
    obtain ⟨b, hb⟩ := hneg_mem (Q - σHom Q) hQ2
    refine ⟨(a, b), ?_⟩
    change ιP a + ιM b = (2 : ℤ) • Q
    rw [ha, hb, two_zsmul]
    abel
  have hrank_prod := rank_eq_of_two_isogeny Φ hker hsurj
  have hprod : Module.rank ℤ (E₀.toAffine.Point × D.toAffine.Point) =
      Module.rank ℤ E₀.toAffine.Point + Module.rank ℤ D.toAffine.Point := by
    let p₁ := LinearMap.fst ℤ E₀.toAffine.Point D.toAffine.Point
    have hrk := LinearMap.rank_range_add_rank_ker p₁
    have hr : Module.rank ℤ (LinearMap.range p₁) = Module.rank ℤ E₀.toAffine.Point := by
      have htop : LinearMap.range p₁ = ⊤ := LinearMap.range_eq_top.mpr fun a ↦ ⟨(a, 0), rfl⟩
      rw [htop, rank_top]
    have hk : Module.rank ℤ (LinearMap.ker p₁) = Module.rank ℤ D.toAffine.Point := by
      let e : LinearMap.ker p₁ ≃ₗ[ℤ] D.toAffine.Point :=
        { toFun := fun x ↦ x.1.2
          invFun := fun b ↦ ⟨(0, b), rfl⟩
          left_inv := fun ⟨⟨a, b⟩, h⟩ ↦ Subtype.ext (Prod.ext (Eq.symm h) rfl)
          right_inv := fun _ ↦ rfl
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      exact e.rank_eq
    rw [hr, hk] at hrk
    exact hrk.symm
  rw [hprod] at hrank_prod
  exact hrank_prod.symm

end QuadraticTwistRankProof

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H3_R3_H2_R1.H2 :=
  QuadraticTwistRankProof.main_H2
