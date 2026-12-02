import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R3_H3_R1
import Mathlib

/-!
# Congruence of L-function Coefficients Modulo 5 from Isomorphic 5-Torsion Representations

We prove `OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R3_H3_R1.H2`:
if two elliptic curves `E, E'` over `ℚ` have `Gal(ℚ̄/ℚ)`-equivariantly isomorphic 5-torsion
subgroups `E[5] ≃+ E'[5]`, then there exists `M > 0` such that
`(5 : ℤ) ∣ E'.LFunction n - E.LFunction n` for all `n` coprime to `M`.

## Proof outline
1. **L-function reduction & short Weierstrass form**: reduce the congruence for all `n` coprime
   to `M` to `5 ∣ a_p(E') - a_p(E)` at primes `p ≥ 7` of good reduction via multiplicativity and
   the 2-term good-prime Euler recurrence, and transform `E, E'` to short Weierstrass models
   preserving both the Galois representation and the good-prime point counts.
2. **Splitting field & Frobenius lift**: prove `E[5]` is finite and nontrivial over `ℚ̄`, adjoin
   all 5-torsion coordinates of `E` and `E'` to obtain a finite Galois number field `L/ℚ`, and
   construct a Frobenius lift `σ ∈ Gal(ℚ̄/ℚ)` stabilizing a maximal ideal `P ∣ p` of `𝓞 L`.
3. **Good-reduction specialization & injectivity on 5-torsion**: construct the reduction group
   homomorphism `E(L) →+ E_p(Ω_p)` via the `P`-adic discrete valuation and prove its injectivity
   on 5-torsion using the formal-group addition congruence in `(-x/y, -1/y)` coordinates, together
   with Frobenius equivariance.
4. **Characteristic polynomial of Frobenius**: extend the function-field height / parallelogram
   law framework (`ptH`) to 3 points `(P, Q, R) = (P, π P, π² P)` and compute `#E(𝔽_{p²}) =
   (p + 1 - a_p)(p + 1 + a_p)` via the norm map `1 + π` and quadratic twist counting, yielding
   `ptH (R - a_p • Q + p • P) = 0` and hence `π² - a_p π + p = 0` on all of `E_p(Ω_p)`.
5. **Trace comparison mod 5**: transfer the Frobenius relation from `y₀ ∈ E_p[5]` to a nonzero
   `y₀' ∈ E'_p[5]`, subtract the characteristic polynomial of `E'_p`, and conclude `5 ∣ a_p(E') - a_p(E)`.
-/

-- ============================================================================
-- Section 1: Variable changes, short Weierstrass reduction, and good-prime L-function congruences
-- ============================================================================

namespace Mod5Sec1

open WeierstrassCurve IsDedekindDomain NumberField
open scoped Classical

section VariableChangePoints

variable {F : Type*} [Field F]

lemma equation_of_variableChange (C : VariableChange F) (W : WeierstrassCurve.Affine F)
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

lemma nonsingular_of_variableChange (C : VariableChange F) (W : WeierstrassCurve.Affine F)
    [W.IsElliptic] {x y : F} (h : W.Nonsingular x y) :
    (C • W).toAffine.Nonsingular ((C.u : F)⁻¹ ^ 2 * (x - C.r))
      ((C.u : F)⁻¹ ^ 3 * (y - C.s * (x - C.r) - C.t)) := by
  have hΔ : (C • W).toAffine.Δ ≠ 0 := by
    change (C • (W : WeierstrassCurve F)).Δ ≠ 0
    rw [WeierstrassCurve.variableChange_Δ]
    exact mul_ne_zero (pow_ne_zero 12 (Units.ne_zero _)) W.isUnit_Δ.ne_zero
  exact (Affine.equation_iff_nonsingular_of_Δ_ne_zero hΔ).mp
    (equation_of_variableChange C W h.1)

lemma negY_of_variableChange (C : VariableChange F) (W : WeierstrassCurve.Affine F) (x y : F) :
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

lemma slope_of_variableChange (C : VariableChange F) (W : WeierstrassCurve.Affine F)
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
      change (C • (W : WeierstrassCurve F)).a₁ = _; rw [WeierstrassCurve.variableChange_a₁, Units.val_inv_eq_inv_val]
    have ha2 : (C • W).toAffine.a₂ = (C.u : F)⁻¹ ^ 2 * (W.a₂ - C.s * W.a₁ + 3 * C.r - C.s ^ 2) := by
      change (C • (W : WeierstrassCurve F)).a₂ = _; rw [WeierstrassCurve.variableChange_a₂, Units.val_inv_eq_inv_val]
    have ha4 : (C • W).toAffine.a₄ = (C.u : F)⁻¹ ^ 4 * (W.a₄ - C.s * W.a₃ + 2 * C.r * W.a₂ -
        (C.t + C.r * C.s) * W.a₁ + 3 * C.r ^ 2 - 2 * C.s * C.t) := by
      change (C • (W : WeierstrassCurve F)).a₄ = _; rw [WeierstrassCurve.variableChange_a₄, Units.val_inv_eq_inv_val]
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

noncomputable def pointMapOfVariableChange (C : VariableChange F) (W : WeierstrassCurve.Affine F)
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
            change (C • (W : WeierstrassCurve F)).a₁ = _; rw [WeierstrassCurve.variableChange_a₁, Units.val_inv_eq_inv_val]
          have ha2 : (C • W).toAffine.a₂ = (C.u : F)⁻¹ ^ 2 * (W.a₂ - C.s * W.a₁ + 3 * C.r - C.s ^ 2) := by
            change (C • (W : WeierstrassCurve F)).a₂ = _; rw [WeierstrassCurve.variableChange_a₂, Units.val_inv_eq_inv_val]
          have ha3 : (C • W).toAffine.a₃ = (C.u : F)⁻¹ ^ 3 * (W.a₃ + C.r * W.a₁ + 2 * C.t) := by
            change (C • (W : WeierstrassCurve F)).a₃ = _; rw [WeierstrassCurve.variableChange_a₃, Units.val_inv_eq_inv_val]
          refine ⟨?_, ?_⟩
          · rw [slope_of_variableChange C W h₁.1 h₂.1 hxy]
            unfold Affine.addX
            rw [ha1, ha2]
            ring
          · rw [slope_of_variableChange C W h₁.1 h₂.1 hxy]
            unfold Affine.addY Affine.negAddY Affine.addX Affine.negY
            rw [ha1, ha2, ha3]
            ring

lemma pointMapOfVariableChange_bijective (C : VariableChange F) (W : WeierstrassCurve.Affine F)
    [W.IsElliptic] : Function.Bijective (pointMapOfVariableChange C W) := by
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

noncomputable def pointEquivOfVariableChange (C : VariableChange F) (W : WeierstrassCurve.Affine F)
    [W.IsElliptic] : W.Point ≃+ (C • W).toAffine.Point :=
  AddEquiv.ofBijective (pointMapOfVariableChange C W) (pointMapOfVariableChange_bijective C W)

end VariableChangePoints

section ShortWeierstrassRat

def shortVarChange (E : WeierstrassCurve.Affine ℚ) : VariableChange ℚ :=
  ⟨1, -E.b₂ / 12, -E.a₁ / 2, -(E.a₃ - E.b₂ * E.a₁ / 12) / 2⟩

def toShortWeierstrass (E : WeierstrassCurve.Affine ℚ) : WeierstrassCurve.Affine ℚ :=
  (shortVarChange E • E).toAffine

lemma toShortWeierstrass_a₁ (E : WeierstrassCurve.Affine ℚ) :
    (toShortWeierstrass E).a₁ = 0 := by
  change (shortVarChange E • (E : WeierstrassCurve ℚ)).a₁ = 0
  rw [WeierstrassCurve.variableChange_a₁]; simp [shortVarChange]; ring

lemma toShortWeierstrass_a₂ (E : WeierstrassCurve.Affine ℚ) :
    (toShortWeierstrass E).a₂ = 0 := by
  change (shortVarChange E • (E : WeierstrassCurve ℚ)).a₂ = 0
  rw [WeierstrassCurve.variableChange_a₂]; simp [shortVarChange, WeierstrassCurve.b₂]; ring

lemma toShortWeierstrass_a₃ (E : WeierstrassCurve.Affine ℚ) :
    (toShortWeierstrass E).a₃ = 0 := by
  change (shortVarChange E • (E : WeierstrassCurve ℚ)).a₃ = 0
  rw [WeierstrassCurve.variableChange_a₃]; simp [shortVarChange]; ring

lemma toShortWeierstrass_Δ (E : WeierstrassCurve.Affine ℚ) :
    (toShortWeierstrass E).Δ = E.Δ := by
  change (shortVarChange E • (E : WeierstrassCurve ℚ)).Δ = E.Δ
  rw [WeierstrassCurve.variableChange_Δ]; simp [shortVarChange]

instance toShortWeierstrass_isElliptic (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] :
    (toShortWeierstrass E).IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff, toShortWeierstrass_Δ]
  exact E.isUnit_Δ

noncomputable def addEquivCast {F : Type*} [Field F] {W₁ W₂ : WeierstrassCurve.Affine F}
    (hW : W₁ = W₂) : W₁.Point ≃+ W₂.Point := by
  subst hW; exact AddEquiv.refl _

lemma addEquivCast_zero {F : Type*} [Field F] {W₁ W₂ : WeierstrassCurve.Affine F}
    (hW : W₁ = W₂) : addEquivCast hW 0 = 0 := by
  subst hW; rfl

lemma addEquivCast_some {F : Type*} [Field F] {W₁ W₂ : WeierstrassCurve.Affine F} (hW : W₁ = W₂)
    (x y : F) (h : W₁.Nonsingular x y) :
    addEquivCast hW (Affine.Point.some x y h) = Affine.Point.some x y (hW ▸ h) := by
  subst hW; rfl

lemma toShortWeierstrass_galoisEquiv (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] :
    ∃ e : (E.baseChange (AlgebraicClosure ℚ)).Point ≃+
          ((toShortWeierstrass E).baseChange (AlgebraicClosure ℚ)).Point,
      ∀ (σ : Field.absoluteGaloisGroup ℚ) (P : (E.baseChange (AlgebraicClosure ℚ)).Point),
        e (Affine.Point.map (W' := E) σ.toAlgHom P) =
          Affine.Point.map (W' := toShortWeierstrass E) σ.toAlgHom (e P) := by
  let C : VariableChange (AlgebraicClosure ℚ) :=
    (shortVarChange E).map (algebraMap ℚ (AlgebraicClosure ℚ))
  have hbase : (C • (E.baseChange (AlgebraicClosure ℚ))).toAffine =
      (toShortWeierstrass E).baseChange (AlgebraicClosure ℚ) := by
    change (C • ((E : WeierstrassCurve ℚ).map (algebraMap ℚ (AlgebraicClosure ℚ)))).toAffine =
      ((shortVarChange E • (E : WeierstrassCurve ℚ)).map (algebraMap ℚ (AlgebraicClosure ℚ))).toAffine
    rw [WeierstrassCurve.map_variableChange]
  have : (E.baseChange (AlgebraicClosure ℚ)).IsElliptic := by
    change ((E : WeierstrassCurve ℚ).map (algebraMap ℚ (AlgebraicClosure ℚ))).IsElliptic
    rw [WeierstrassCurve.isElliptic_iff, WeierstrassCurve.map_Δ]
    exact E.isUnit_Δ.map _
  let e0 := pointEquivOfVariableChange C (E.baseChange (AlgebraicClosure ℚ))
  let eCast := addEquivCast hbase
  refine ⟨e0.trans eCast, fun σ P ↦ ?_⟩
  cases P with
  | zero =>
    change eCast (e0 (Affine.Point.map (W' := E) σ.toAlgHom 0)) =
      Affine.Point.map (W' := toShortWeierstrass E) σ.toAlgHom (eCast (e0 0))
    simp only [map_zero]
  | some x y h =>
    have hfix : ∀ q : ℚ, σ.toAlgHom (algebraMap ℚ (AlgebraicClosure ℚ) q) =
        algebraMap ℚ (AlgebraicClosure ℚ) q := fun q ↦ σ.toAlgHom.commutes q
    have hnsσ : (E.baseChange (AlgebraicClosure ℚ)).Nonsingular (σ.toAlgHom x) (σ.toAlgHom y) :=
      (E.baseChange_nonsingular σ.toAlgHom.injective x y).mpr h
    have hL : (e0.trans eCast) (Affine.Point.map (W' := E) σ.toAlgHom (Affine.Point.some x y h)) =
        Affine.Point.some ((C.u : AlgebraicClosure ℚ)⁻¹ ^ 2 * (σ.toAlgHom x - C.r))
          ((C.u : AlgebraicClosure ℚ)⁻¹ ^ 3 * (σ.toAlgHom y - C.s * (σ.toAlgHom x - C.r) - C.t))
          (hbase ▸ nonsingular_of_variableChange C (E.baseChange (AlgebraicClosure ℚ)) hnsσ) := by
      exact addEquivCast_some hbase _ _ _
    have hns1 : ((toShortWeierstrass E).baseChange (AlgebraicClosure ℚ)).Nonsingular
        ((C.u : AlgebraicClosure ℚ)⁻¹ ^ 2 * (x - C.r))
        ((C.u : AlgebraicClosure ℚ)⁻¹ ^ 3 * (y - C.s * (x - C.r) - C.t)) :=
      hbase ▸ nonsingular_of_variableChange C (E.baseChange (AlgebraicClosure ℚ)) h
    have hR : Affine.Point.map (W' := toShortWeierstrass E) σ.toAlgHom
          ((e0.trans eCast) (Affine.Point.some x y h)) =
        Affine.Point.some (σ.toAlgHom ((C.u : AlgebraicClosure ℚ)⁻¹ ^ 2 * (x - C.r)))
          (σ.toAlgHom ((C.u : AlgebraicClosure ℚ)⁻¹ ^ 3 * (y - C.s * (x - C.r) - C.t)))
          (((toShortWeierstrass E).baseChange_nonsingular σ.toAlgHom.injective _ _).mpr hns1) := by
      have h1 : (e0.trans eCast) (Affine.Point.some x y h) =
          Affine.Point.some ((C.u : AlgebraicClosure ℚ)⁻¹ ^ 2 * (x - C.r))
            ((C.u : AlgebraicClosure ℚ)⁻¹ ^ 3 * (y - C.s * (x - C.r) - C.t)) hns1 :=
        addEquivCast_some hbase _ _ _
      rw [h1]; rfl
    rw [hL, hR, Affine.Point.some.injEq]
    have hCu : (C.u : AlgebraicClosure ℚ) = 1 := by simp [C, VariableChange.map, shortVarChange]
    have hCr : σ.toAlgHom C.r = C.r := hfix _
    have hCs : σ.toAlgHom C.s = C.s := hfix _
    have hCt : σ.toAlgHom C.t = C.t := hfix _
    refine ⟨?_, ?_⟩
    · simp only [hCu, inv_one, one_pow, one_mul, map_sub, hCr]
    · simp only [hCu, inv_one, one_pow, one_mul, map_sub, map_mul, hCr, hCs, hCt]

end ShortWeierstrassRat

section LFunctionGoodPrimes

lemma coeff_rec_two (a q : ℤ) (g : PowerSeries ℤ)
    (h : (1 - PowerSeries.C a * PowerSeries.X + PowerSeries.C q * PowerSeries.X ^ 2) * g = 1) :
    PowerSeries.coeff 0 g = 1 ∧ PowerSeries.coeff 1 g = a ∧
    ∀ k : ℕ, PowerSeries.coeff (k + 2) g =
      a * PowerSeries.coeff (k + 1) g - q * PowerSeries.coeff k g := by
  have e : (1 - PowerSeries.C a * PowerSeries.X + PowerSeries.C q * PowerSeries.X ^ 2) * g =
      g - PowerSeries.C a * (PowerSeries.X * g) +
        PowerSeries.C q * (PowerSeries.X * (PowerSeries.X * g)) := by ring
  rw [e] at h
  have h0 := congrArg (PowerSeries.coeff 0) h
  have h1 := congrArg (PowerSeries.coeff 1) h
  simp only [map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
    PowerSeries.coeff_zero_X_mul, PowerSeries.coeff_one] at h0 h1
  have hc0 : PowerSeries.coeff 0 g = 1 := by simpa using h0
  refine ⟨hc0, ?_, fun k ↦ ?_⟩
  · rw [hc0] at h1; simp at h1; linarith
  · have h2 := congrArg (PowerSeries.coeff (k + 2)) h
    simp only [map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_one] at h2
    simp at h2; linarith

lemma localPolynomial_coeff_zero' {R K : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) :
    (W.localPolynomial R).coeff 0 = 1 := by
  unfold WeierstrassCurve.localPolynomial
  split_ifs <;> simp

lemma localPowerSeries_constantCoeff' {R K : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) :
    PowerSeries.constantCoeff (W.localPowerSeries R) = 1 := by
  unfold WeierstrassCurve.localPowerSeries
  have h0 : PowerSeries.constantCoeff ((W.localPolynomial R : PowerSeries ℤ)) = 1 := by
    rw [Polynomial.constantCoeff_coe, localPolynomial_coeff_zero']
  have hmul := PowerSeries.mul_invOfUnit (W.localPolynomial R : PowerSeries ℤ) 1 h0
  have hc := congrArg PowerSeries.constantCoeff hmul
  rw [map_mul, map_one, h0, one_mul] at hc
  exact hc

lemma card_residue (v : HeightOneSpectrum (𝓞 ℚ)) :
    Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) =
      ((Rat.HeightOneSpectrum.primesEquiv v : Nat.Primes) : ℕ) := by
  have : Fact ((Rat.HeightOneSpectrum.primesEquiv v : Nat.Primes) : ℕ).Prime :=
    ⟨(Rat.HeightOneSpectrum.primesEquiv v).2⟩
  rw [Nat.card_congr (IsLocalRing.ResidueField.mapEquiv
      (Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v).toAlgEquiv.toRingEquiv).toEquiv,
    Nat.card_congr PadicInt.residueField.toEquiv, Nat.card_zmod]

lemma isMultiplicative_LFunction_rat (W : WeierstrassCurve ℚ) :
    W.LFunction.IsMultiplicative := by
  unfold WeierstrassCurve.LFunction
  refine ArithmeticFunction.isMultiplicative_eulerProduct _ fun v ↦ ?_
  unfold WeierstrassCurve.localEulerFactor
  refine ArithmeticFunction.isMultiplicative_ofPowerSeries_of_isPrimePow _ ?_ _
    (localPowerSeries_constantCoeff' _)
  rw [card_residue]
  exact (Rat.HeightOneSpectrum.primesEquiv v).2.isPrimePow

lemma mul_apply_pow_congr {p : ℕ} (hp : p.Prime) {A A' B B' : ArithmeticFunction ℤ}
    (hA : ∀ j, A (p ^ j) = A' (p ^ j)) (hB : ∀ j, B (p ^ j) = B' (p ^ j)) (k : ℕ) :
    (A * B) (p ^ k) = (A' * B') (p ^ k) := by
  rw [ArithmeticFunction.mul_apply, ArithmeticFunction.mul_apply]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  have hx' := Nat.mem_divisorsAntidiagonal.mp hx
  obtain ⟨i, -, hi⟩ := (Nat.dvd_prime_pow hp).mp (Dvd.intro _ hx'.1)
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow hp).mp (Dvd.intro_left _ hx'.1)
  rw [hi, hj, hA, hB]

lemma prod_apply_pow_eq_one {ι : Type*} (s : Finset ι) (F : ι → ArithmeticFunction ℤ)
    {p : ℕ} (hp : p.Prime)
    (hF : ∀ i ∈ s, ∀ j, F i (p ^ j) = (1 : ArithmeticFunction ℤ) (p ^ j)) :
    ∀ j, (∏ i ∈ s, F i) (p ^ j) = (1 : ArithmeticFunction ℤ) (p ^ j) := by
  refine Finset.prod_induction F
    (fun G ↦ ∀ j, G (p ^ j) = (1 : ArithmeticFunction ℤ) (p ^ j)) ?_ (fun j ↦ rfl) hF
  intro A B hA hB j
  rw [mul_apply_pow_congr hp hA hB j, one_mul]

lemma other_factor (f : PowerSeries ℤ) (hf : PowerSeries.constantCoeff f = 1) {l p : ℕ}
    (hl : l.Prime) (hp : p.Prime) (hne : l ≠ p) (j : ℕ) :
    ArithmeticFunction.ofPowerSeries l f (p ^ j) = (1 : ArithmeticFunction ℤ) (p ^ j) := by
  rcases j with _ | j
  · simp [hf]
  · have hpj : 1 < p ^ (j + 1) := Nat.one_lt_pow (Nat.succ_ne_zero j) hp.one_lt
    have hn : ¬∃ m, (fun x ↦ l ^ x) m = p ^ (j + 1) := by
      rintro ⟨m, hm⟩
      have hm' : l ^ m = p ^ (j + 1) := hm
      rcases m with _ | m
      · rw [pow_zero] at hm'; omega
      · have hd : l ∣ p ^ (j + 1) := hm' ▸ dvd_pow_self l (Nat.succ_ne_zero m)
        exact hne ((Nat.prime_dvd_prime_iff_eq hl hp).mp (hl.dvd_of_dvd_pow hd))
    rw [ArithmeticFunction.ofPowerSeries_apply hl.one_lt, Function.extend_apply' _ _ _ hn,
      Pi.zero_apply, ArithmeticFunction.one_apply_ne hpj.ne']

lemma northcott_card : Northcott (fun v : HeightOneSpectrum (𝓞 ℚ) ↦
    Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))) := by
  refine ⟨fun b ↦ ?_⟩
  simp only [card_residue]
  have hinj : Function.Injective (fun v : HeightOneSpectrum (𝓞 ℚ) ↦
      ((Rat.HeightOneSpectrum.primesEquiv v : Nat.Primes) : ℕ)) :=
    Subtype.val_injective.comp Rat.HeightOneSpectrum.primesEquiv.injective
  exact (Set.finite_Iic b).preimage hinj.injOn

lemma LFunction_apply_pow (W : WeierstrassCurve ℚ) (v : HeightOneSpectrum (𝓞 ℚ)) {p : ℕ}
    (hp : p.Prime) (hv : ((Rat.HeightOneSpectrum.primesEquiv v : Nat.Primes) : ℕ) = p) (k : ℕ) :
    W.LFunction (p ^ k) = PowerSeries.coeff k
      ((W.baseChange (v.adicCompletion ℚ)).localPowerSeries (v.adicCompletionIntegers ℚ)) := by
  have hother : ∀ w : HeightOneSpectrum (𝓞 ℚ), w ≠ v → ∀ j,
      ArithmeticFunction.ofPowerSeries
        (Nat.card (IsLocalRing.ResidueField (w.adicCompletionIntegers ℚ)))
        ((W.baseChange (w.adicCompletion ℚ)).localPowerSeries (w.adicCompletionIntegers ℚ))
        (p ^ j) = (1 : ArithmeticFunction ℤ) (p ^ j) := by
    intro w hw j
    rw [card_residue]
    refine other_factor _ (localPowerSeries_constantCoeff' _)
      (Rat.HeightOneSpectrum.primesEquiv w).2 hp ?_ j
    intro h
    apply hw
    apply Rat.HeightOneSpectrum.primesEquiv.injective
    exact Subtype.ext (h.trans hv.symm)
  have := northcott_card
  obtain ⟨s, hs, hvs⟩ := ((ArithmeticFunction.tendsTo_eulerProduct_ofPowerSeries
    (fun w : HeightOneSpectrum (𝓞 ℚ) ↦
      Nat.card (IsLocalRing.ResidueField (w.adicCompletionIntegers ℚ)))
    (fun w ↦ (W.baseChange (w.adicCompletion ℚ)).localPowerSeries (w.adicCompletionIntegers ℚ))
    (fun w ↦ localPowerSeries_constantCoeff' _) (p ^ k)).and
    (Filter.eventually_ge_atTop {v})).exists
  unfold WeierstrassCurve.LFunction WeierstrassCurve.localEulerFactor
  rw [← hs]
  have hv' : v ∈ s := Finset.singleton_subset_iff.mp hvs
  rw [← Finset.mul_prod_erase s _ hv',
    mul_apply_pow_congr hp (fun j ↦ rfl) (prod_apply_pow_eq_one (s.erase v) _ hp
      (fun i hi ↦ hother i (Finset.ne_of_mem_erase hi))) k, mul_one]
  have hcard : Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) = p := by
    rw [card_residue, hv]
  rw [hcard, ArithmeticFunction.ofPowerSeries_apply_pow hp.one_lt]

/-- In a DVR `R` with fraction field `K`, elements of valuation `≤ 1` lie in `R`. -/
lemma dvr_exists_lift_of_valuation_le_one {R K : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    {x : K} (hx : (IsDiscreteValuationRing.maximalIdeal R).valuation K x ≤ 1) :
    ∃ r : R, algebraMap R K r = x := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := R) x
  have hb0 : (b : R) ≠ 0 := nonZeroDivisors.ne_zero hb
  by_cases ha0 : a = 0
  · exact ⟨0, by simp [ha0]⟩
  have hle : (IsDiscreteValuationRing.maximalIdeal R).intValuation a ≤
      (IsDiscreteValuationRing.maximalIdeal R).intValuation b := by
    rw [map_div₀, HeightOneSpectrum.valuation_of_algebraMap,
      HeightOneSpectrum.valuation_of_algebraMap] at hx
    have hbp : 0 < (IsDiscreteValuationRing.maximalIdeal R).intValuation b :=
      zero_lt_iff.mpr (HeightOneSpectrum.intValuation_ne_zero _ b hb0)
    rwa [div_le_one₀ hbp] at hx
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  obtain ⟨m, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha0 hϖ
  obtain ⟨n, v, hv⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hb0 hϖ
  have hmn : n ≤ m := by
    have hval_pow : ∀ (k : ℕ) (w : Rˣ),
        (IsDiscreteValuationRing.maximalIdeal R).intValuation ((w : R) * ϖ ^ k) =
          (IsDiscreteValuationRing.maximalIdeal R).intValuation ϖ ^ k := by
      intro k w
      rw [map_mul, map_pow, HeightOneSpectrum.intValuation_eq_one_iff.mpr (by
        intro hmem
        exact (IsLocalRing.maximalIdeal.isMaximal R).ne_top
          (Ideal.eq_top_of_isUnit_mem _ hmem w.isUnit)), one_mul]
    rw [hu, hv, hval_pow, hval_pow] at hle
    have hϖ_lt : (IsDiscreteValuationRing.maximalIdeal R).intValuation ϖ < 1 := by
      rw [HeightOneSpectrum.intValuation_lt_one_iff_mem]
      exact (IsLocalRing.mem_maximalIdeal ϖ).mpr hϖ.not_isUnit
    have hϖ_pos : 0 < (IsDiscreteValuationRing.maximalIdeal R).intValuation ϖ :=
      zero_lt_iff.mpr (HeightOneSpectrum.intValuation_ne_zero _ ϖ hϖ.ne_zero)
    by_contra hlt
    have hlt' : m < n := Nat.lt_of_not_ge hlt
    have hgt : (IsDiscreteValuationRing.maximalIdeal R).intValuation ϖ ^ n <
        (IsDiscreteValuationRing.maximalIdeal R).intValuation ϖ ^ m :=
      pow_lt_pow_right_of_lt_one₀ hϖ_pos hϖ_lt hlt'
    exact not_lt_of_ge hle hgt
  refine ⟨((u * v⁻¹ : Rˣ) : R) * ϖ ^ (m - n), ?_⟩
  rw [eq_div_iff (map_ne_zero_of_mem_nonZeroDivisors (algebraMap R K)
    (IsFractionRing.injective R K) hb)]
  rw [← map_mul]
  congr 1
  rw [hu, hv]
  calc (((u * v⁻¹ : Rˣ) : R) * ϖ ^ (m - n)) * ((v : R) * ϖ ^ n)
      = ((u : R) * ((v⁻¹ : Rˣ) * (v : R))) * (ϖ ^ (m - n) * ϖ ^ n) := by
          rw [Units.val_mul]; ring
    _ = (u : R) * ϖ ^ m := by
        rw [← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one, ← pow_add,
          Nat.sub_add_cancel hmn]

lemma dvr_isUnit_of_valuation_eq_one {R K : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    {r : R} (hr : (IsDiscreteValuationRing.maximalIdeal R).valuation K (algebraMap R K r) = 1) :
    IsUnit r := by
  rw [HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.intValuation_eq_one_iff] at hr
  exact (IsLocalRing.notMem_maximalIdeal).mp hr

/-- If `W` is integral over a DVR `R` with `2, 3 ∈ Rˣ` and `val(W.Δ) = 1`, then
    `(W.minimal R).HasGoodReduction R` and its reduction has the same point count as
    `((W.integralModel R).map (IsLocalRing.residue R))`. -/
lemma good_reduction_card_eq {R K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) [hInt : W.IsIntegral R]
    (hΔ : (IsDiscreteValuationRing.maximalIdeal R).valuation K W.Δ = 1)
    (h2 : IsUnit (2 : R)) (h3 : IsUnit (3 : R)) :
    (W.minimal R).HasGoodReduction R ∧
    Nat.card ((W.minimal R).reduction R).toAffine.Point =
      Nat.card ((W.integralModel R).map (IsLocalRing.residue R)).toAffine.Point := by
  let v := IsDiscreteValuationRing.maximalIdeal R
  let C : VariableChange K := (W.exists_isMinimal R).choose
  have hmin : W.minimal R = C • W := rfl
  have hmin_isMin : (W.minimal R).IsMinimal R := inferInstance
  have hmin_isInt : (W.minimal R).IsIntegral R := inferInstance
  have hval_min_le : v.valuation K (W.minimal R).Δ ≤ 1 := by
    rw [← WeierstrassCurve.integralModel_Δ_eq R (W.minimal R)]
    exact HeightOneSpectrum.valuation_le_one v _
  have hval_min_ge : 1 ≤ v.valuation K (W.minimal R).Δ := by
    have hmax := hmin_isMin.val_Δ_maximal
    have hCinv : (C⁻¹ • (W.minimal R)).IsIntegral R := by
      rw [hmin, inv_smul_smul]; exact hInt
    have hcmp := hmax.2 hCinv
    dsimp only at hcmp
    rw [one_smul, hmin, inv_smul_smul] at hcmp
    have h1 : (WeierstrassCurve.valuation_Δ_aux R W : WithZero (Multiplicative ℤ)) = 1 := by
      rw [WeierstrassCurve.valuation_Δ_aux_eq_of_isIntegral R W]; exact hΔ
    have h2' : (WeierstrassCurve.valuation_Δ_aux R (C • W) : WithZero (Multiplicative ℤ)) =
        v.valuation K (W.minimal R).Δ := by
      rw [← hmin, WeierstrassCurve.valuation_Δ_aux_eq_of_isIntegral R (W.minimal R)]
    have hle_aux : WeierstrassCurve.valuation_Δ_aux R (C • W) ≤
        WeierstrassCurve.valuation_Δ_aux R W := by
      change (WeierstrassCurve.valuation_Δ_aux R (C • W) : WithZero (Multiplicative ℤ)) ≤
        (WeierstrassCurve.valuation_Δ_aux R W : WithZero (Multiplicative ℤ))
      rw [h1, h2']; exact hval_min_le
    have hge_aux := hcmp hle_aux
    change (WeierstrassCurve.valuation_Δ_aux R W : WithZero (Multiplicative ℤ)) ≤
      (WeierstrassCurve.valuation_Δ_aux R (C • W) : WithZero (Multiplicative ℤ)) at hge_aux
    rwa [h1, h2'] at hge_aux
  have hΔ_min : v.valuation K (W.minimal R).Δ = 1 := le_antisymm hval_min_le hval_min_ge
  have hgood : (W.minimal R).HasGoodReduction R := ⟨hΔ_min⟩
  refine ⟨hgood, ?_⟩
  have hu_val : v.valuation K (C.u : K) = 1 := by
    have hΔC : v.valuation K (C.u : K)⁻¹ ^ 12 * 1 = 1 := by
      have := hΔ_min
      rw [hmin, WeierstrassCurve.variableChange_Δ, Units.val_inv_eq_inv_val,
        map_mul, map_pow, hΔ] at this
      exact this
    rw [mul_one] at hΔC
    have hinv_val : v.valuation K (C.u : K)⁻¹ = 1 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hpos : (0 : WithZero (Multiplicative ℤ)) < v.valuation K (C.u : K)⁻¹ :=
          zero_lt_iff.mpr (by rw [Valuation.ne_zero_iff]; exact inv_ne_zero C.u.ne_zero)
        exact ne_of_lt (pow_lt_one₀ hpos.le hlt (by norm_num)) hΔC
      · exact ne_of_gt (one_lt_pow₀ hgt (by norm_num)) hΔC
    have hmul : v.valuation K (C.u : K) * v.valuation K (C.u : K)⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel₀ C.u.ne_zero, map_one]
    rw [hinv_val, mul_one] at hmul
    exact hmul
  obtain ⟨uR, huR⟩ := dvr_exists_lift_of_valuation_le_one (le_of_eq hu_val)
  have huR_unit : IsUnit uR := dvr_isUnit_of_valuation_eq_one (by rw [huR]; exact hu_val)
  have hdivR : ∀ (c : R), IsUnit c → ∀ x : K,
      (∃ r : R, algebraMap R K r = algebraMap R K c * x) → ∃ r : R, algebraMap R K r = x := by
    rintro c ⟨cu, rfl⟩ x ⟨r, hr⟩
    refine ⟨((cu⁻¹ : Rˣ) : R) * r, ?_⟩
    rw [map_mul, hr, ← mul_assoc, ← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
      map_one, one_mul]
  have h12_unit : IsUnit (12 : R) := by
    have : (12 : R) = 2 * 2 * 3 := by norm_num
    rw [this]; exact (h2.mul h2).mul h3
  have hr_ex : ∃ rR : R, algebraMap R K rR = C.r := by
    apply hdivR 12 h12_unit
    have h1 : algebraMap R K 12 * C.r = (C.u : K) ^ 2 * (W.minimal R).b₂ - W.b₂ := by
      rw [hmin, WeierstrassCurve.variableChange_b₂]
      have hu : (C.u : K) ≠ 0 := C.u.ne_zero
      simp only [map_ofNat, Units.val_inv_eq_inv_val]
      field_simp [hu]; ring
    rw [h1]
    exact ⟨uR ^ 2 * ((W.minimal R).integralModel R).b₂ - (W.integralModel R).b₂, by
      rw [map_sub, map_mul, map_pow, huR, WeierstrassCurve.integralModel_b₂_eq,
        WeierstrassCurve.integralModel_b₂_eq]⟩
  obtain ⟨rR, hrR⟩ := hr_ex
  have hs_ex : ∃ sR : R, algebraMap R K sR = C.s := by
    apply hdivR 2 h2
    have h1 : algebraMap R K 2 * C.s = (C.u : K) * (W.minimal R).a₁ - W.a₁ := by
      rw [hmin, WeierstrassCurve.variableChange_a₁]
      have hu : (C.u : K) ≠ 0 := C.u.ne_zero
      simp only [map_ofNat, Units.val_inv_eq_inv_val]; field_simp [hu]; ring
    rw [h1]
    exact ⟨uR * ((W.minimal R).integralModel R).a₁ - (W.integralModel R).a₁, by
      rw [map_sub, map_mul, huR]
      have ha1 := congrArg WeierstrassCurve.a₁ (WeierstrassCurve.baseChange_integralModel_eq R W)
      have ha1' := congrArg WeierstrassCurve.a₁
        (WeierstrassCurve.baseChange_integralModel_eq R (W.minimal R))
      simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map] at ha1 ha1'
      rw [ha1, ha1']⟩
  obtain ⟨sR, hsR⟩ := hs_ex
  have ht_ex : ∃ tR : R, algebraMap R K tR = C.t := by
    apply hdivR 2 h2
    have h1 : algebraMap R K 2 * C.t =
        (C.u : K) ^ 3 * (W.minimal R).a₃ - W.a₃ - C.r * W.a₁ := by
      rw [hmin, WeierstrassCurve.variableChange_a₃]
      have hu : (C.u : K) ≠ 0 := C.u.ne_zero
      simp only [map_ofNat, Units.val_inv_eq_inv_val]; field_simp [hu]; ring
    rw [h1]
    exact ⟨uR ^ 3 * ((W.minimal R).integralModel R).a₃ - (W.integralModel R).a₃ -
        rR * (W.integralModel R).a₁, by
      rw [map_sub, map_sub, map_mul, map_pow, map_mul, huR, hrR]
      have ha1 := congrArg WeierstrassCurve.a₁ (WeierstrassCurve.baseChange_integralModel_eq R W)
      have ha3 := congrArg WeierstrassCurve.a₃ (WeierstrassCurve.baseChange_integralModel_eq R W)
      have ha3' := congrArg WeierstrassCurve.a₃
        (WeierstrassCurve.baseChange_integralModel_eq R (W.minimal R))
      simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map] at ha1 ha3 ha3'
      rw [ha1, ha3, ha3']⟩
  obtain ⟨tR, htR⟩ := ht_ex
  let CR : VariableChange R := ⟨huR_unit.unit, rR, sR, tR⟩
  have hCR_map : CR.map (algebraMap R K) = C := by
    ext
    · exact huR
    · exact hrR
    · exact hsR
    · exact htR
  have hmodel_eq : CR • (W.integralModel R) = (W.minimal R).integralModel R := by
    have hinj := IsFractionRing.injective R K
    have hbase : (CR • (W.integralModel R)).map (algebraMap R K) =
        ((W.minimal R).integralModel R).map (algebraMap R K) := by
      rw [← WeierstrassCurve.map_variableChange, hCR_map]
      change C • (W.integralModel R).baseChange K = ((W.minimal R).integralModel R).baseChange K
      rw [WeierstrassCurve.baseChange_integralModel_eq, WeierstrassCurve.baseChange_integralModel_eq]
      exact hmin.symm
    cases W1 : CR • (W.integralModel R)
    cases W2 : (W.minimal R).integralModel R
    rw [W1, W2] at hbase
    simp only [WeierstrassCurve.map, WeierstrassCurve.mk.injEq] at hbase
    rcases hbase with ⟨h1, h2', h3', h4, h6⟩
    exact congr (congr (congr (congr (congrArg WeierstrassCurve.mk (hinj h1)) (hinj h2'))
      (hinj h3')) (hinj h4)) (hinj h6)
  have hred_eq : (W.minimal R).reduction R =
      (CR.map (IsLocalRing.residue R)) • ((W.integralModel R).map (IsLocalRing.residue R)) := by
    unfold WeierstrassCurve.reduction
    rw [← hmodel_eq, WeierstrassCurve.map_variableChange]
  have : ((W.integralModel R).map (IsLocalRing.residue R)).toAffine.IsElliptic := by
    change ((W.integralModel R).map (IsLocalRing.residue R)).IsElliptic
    rw [WeierstrassCurve.isElliptic_iff, WeierstrassCurve.map_Δ, isUnit_iff_ne_zero, ne_eq,
      IsLocalRing.residue_eq_zero_iff]
    intro hmem
    have hlt : v.valuation K (algebraMap R K (W.integralModel R).Δ) < 1 :=
      (HeightOneSpectrum.valuation_lt_one_iff_mem v _).mpr hmem
    rw [WeierstrassCurve.integralModel_Δ_eq, hΔ] at hlt
    exact lt_irrefl 1 hlt
  rw [hred_eq]
  exact (Nat.card_congr (pointEquivOfVariableChange
    (CR.map (IsLocalRing.residue R))
    ((W.integralModel R).map (IsLocalRing.residue R)).toAffine).toEquiv).symm

/-- Rational reduction modulo a prime `p` for rationals with denominator not divisible by `p`. -/
def ratModP (p : ℕ) (q : ℚ) : ZMod p :=
  (q.num : ZMod p) * ((q.den : ZMod p))⁻¹

lemma ratModP_mul_den {p : ℕ} [Fact p.Prime] {q : ℚ} (hq : ¬ p ∣ q.den) :
    ratModP p q * (q.den : ZMod p) = (q.num : ZMod p) := by
  unfold ratModP
  have hne : (q.den : ZMod p) ≠ 0 := by
    intro h0; exact hq ((ZMod.natCast_eq_zero_iff _ _).mp h0)
  rw [mul_assoc, inv_mul_cancel₀ hne, mul_one]

/-- Reduction of a rational Weierstrass curve modulo a prime `p`. -/
def reduceCurveModP (W : WeierstrassCurve ℚ) (p : ℕ) : WeierstrassCurve (ZMod p) where
  a₁ := ratModP p W.a₁
  a₂ := ratModP p W.a₂
  a₃ := ratModP p W.a₃
  a₄ := ratModP p W.a₄
  a₆ := ratModP p W.a₆

/-- For a prime `p` not dividing `6`, the denominators of `W.aᵢ`, or `W.Δ`'s numerator/denominator,
    `W.LFunction (p^k)` satisfies the good-reduction recurrence with `a_p = p + 1 - #W_p(ZMod p)`. -/
lemma LFunction_good_prime (W : WeierstrassCurve ℚ) {p : ℕ} (hp : p.Prime)
    (h2 : p ≠ 2) (h3 : p ≠ 3)
    (ha₁ : ¬ p ∣ W.a₁.den) (ha₂ : ¬ p ∣ W.a₂.den) (ha₃ : ¬ p ∣ W.a₃.den)
    (ha₄ : ¬ p ∣ W.a₄.den) (ha₆ : ¬ p ∣ W.a₆.den)
    (hΔn : ¬ p ∣ W.Δ.num.natAbs) (hΔd : ¬ p ∣ W.Δ.den) :
    (reduceCurveModP W p).IsElliptic ∧
    W.LFunction 1 = 1 ∧
    W.LFunction p = (p : ℤ) + 1 - (Nat.card (reduceCurveModP W p).toAffine.Point : ℤ) ∧
    ∀ k : ℕ, W.LFunction (p ^ (k + 2)) =
      W.LFunction p * W.LFunction (p ^ (k + 1)) - (p : ℤ) * W.LFunction (p ^ k) := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨v, hv⟩ := (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).surjective ⟨p, hp⟩
  have hv' : ((Rat.HeightOneSpectrum.primesEquiv v : Nat.Primes) : ℕ) = p := by rw [hv]
  let R := v.adicCompletionIntegers ℚ
  let K := v.adicCompletion ℚ
  let ePadic : R ≃+* ℤ_[p] :=
    (Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v).toAlgEquiv.toRingEquiv.trans
      (hv' ▸ RingEquiv.refl _)
  let eRes : IsLocalRing.ResidueField R ≃+* ZMod p :=
    (IsLocalRing.ResidueField.mapEquiv ePadic).trans PadicInt.residueField
  have hnat_unit_R : ∀ n : ℕ, ¬ p ∣ n → IsUnit (n : R) := by
    intro n hn
    have hres : eRes (IsLocalRing.residue R (n : R)) ≠ 0 := by
      rw [map_natCast, map_natCast]
      intro h0
      exact hn ((ZMod.natCast_eq_zero_iff n p).mp h0)
    have hres' : IsLocalRing.residue R (n : R) ≠ 0 := fun h ↦ hres (by rw [h, map_zero])
    exact IsLocalRing.notMem_maximalIdeal.mp ((IsLocalRing.residue_eq_zero_iff _).not.mp hres')
  have hlift_rat : ∀ q : ℚ, ¬ p ∣ q.den →
      ∃ r : R, algebraMap R K r = algebraMap ℚ K q ∧
        eRes (IsLocalRing.residue R r) = ratModP p q := by
    intro q hq
    obtain ⟨u, hu⟩ := hnat_unit_R q.den hq
    refine ⟨(q.num : R) * (u⁻¹ : Rˣ), ?_, ?_⟩
    · have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ K).injective
      have hden0 : (q.den : K) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
      conv_rhs => rw [← Rat.num_div_den q]
      rw [map_div₀, map_intCast, map_natCast, eq_div_iff hden0, map_mul, mul_assoc]
      have hmul1 : algebraMap R K ((u⁻¹ : Rˣ) : R) * (q.den : K) = 1 := by
        rw [← map_natCast (algebraMap R K), ← map_mul, ← hu, ← Units.val_mul, inv_mul_cancel,
          Units.val_one, map_one]
      rw [hmul1, mul_one, map_intCast]
    · have hden_ne : (q.den : ZMod p) ≠ 0 := fun h0 ↦ hq ((ZMod.natCast_eq_zero_iff _ _).mp h0)
      apply mul_right_cancel₀ hden_ne
      rw [ratModP_mul_den hq]
      rw [← map_natCast eRes, ← map_natCast (IsLocalRing.residue R), ← map_mul, ← map_mul,
        mul_assoc, ← hu, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one,
        map_intCast, map_intCast]
  obtain ⟨r₁, hr₁, hm₁⟩ := hlift_rat W.a₁ ha₁
  obtain ⟨r₂, hr₂, hm₂⟩ := hlift_rat W.a₂ ha₂
  obtain ⟨r₃, hr₃, hm₃⟩ := hlift_rat W.a₃ ha₃
  obtain ⟨r₄, hr₄, hm₄⟩ := hlift_rat W.a₄ ha₄
  obtain ⟨r₆, hr₆, hm₆⟩ := hlift_rat W.a₆ ha₆
  let WK : WeierstrassCurve K := W.baseChange K
  have hWK_int : WK.IsIntegral R :=
    WeierstrassCurve.isIntegral_of_exists_lift R ⟨r₁, hr₁⟩ ⟨r₂, hr₂⟩ ⟨r₃, hr₃⟩ ⟨r₄, hr₄⟩ ⟨r₆, hr₆⟩
  have hmodel_map : ((WK.integralModel R).map (IsLocalRing.residue R)).map eRes.toRingHom =
      reduceCurveModP W p := by
    have hcoeff : ∀ (r : R) (q : ℚ), algebraMap R K r = algebraMap ℚ K q →
        ∀ (r' : R), algebraMap R K r' = algebraMap ℚ K q → r = r' := fun r _ h1 r' h2 ↦
      IsFractionRing.injective R K (h1.trans h2.symm)
    have hbase := WeierstrassCurve.baseChange_integralModel_eq R WK
    have ha1_eq : (WK.integralModel R).a₁ = r₁ := hcoeff _ W.a₁ (congrArg WeierstrassCurve.a₁ hbase) r₁ hr₁
    have ha2_eq : (WK.integralModel R).a₂ = r₂ := hcoeff _ W.a₂ (congrArg WeierstrassCurve.a₂ hbase) r₂ hr₂
    have ha3_eq : (WK.integralModel R).a₃ = r₃ := hcoeff _ W.a₃ (congrArg WeierstrassCurve.a₃ hbase) r₃ hr₃
    have ha4_eq : (WK.integralModel R).a₄ = r₄ := hcoeff _ W.a₄ (congrArg WeierstrassCurve.a₄ hbase) r₄ hr₄
    have ha6_eq : (WK.integralModel R).a₆ = r₆ := hcoeff _ W.a₆ (congrArg WeierstrassCurve.a₆ hbase) r₆ hr₆
    simp only [WeierstrassCurve.map, reduceCurveModP, ha1_eq, ha2_eq, ha3_eq, ha4_eq, ha6_eq]
    congr 1
  have hΔ_val : (IsDiscreteValuationRing.maximalIdeal R).valuation K WK.Δ = 1 := by
    obtain ⟨rΔ, hrΔ, hmΔ⟩ := hlift_rat W.Δ hΔd
    have hΔ_eq : (WK.integralModel R).Δ = rΔ :=
      IsFractionRing.injective R K ((WeierstrassCurve.integralModel_Δ_eq R WK).trans
        ((WeierstrassCurve.map_Δ W (algebraMap ℚ K)).trans hrΔ.symm))
    have hrΔ_unit : IsUnit rΔ := by
      have hres_ne : eRes (IsLocalRing.residue R rΔ) ≠ 0 := by
        rw [hmΔ]; unfold ratModP
        have hn : (W.Δ.num : ZMod p) ≠ 0 := fun h0 ↦
          hΔn (Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h0))
        have hd : (W.Δ.den : ZMod p) ≠ 0 := fun h0 ↦
          hΔd ((ZMod.natCast_eq_zero_iff _ p).mp h0)
        exact mul_ne_zero hn (inv_ne_zero hd)
      exact IsLocalRing.notMem_maximalIdeal.mp
        ((IsLocalRing.residue_eq_zero_iff _).not.mp (fun h ↦ hres_ne (by rw [h, map_zero])))
    rw [← WeierstrassCurve.integralModel_Δ_eq R WK, hΔ_eq,
      HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.intValuation_eq_one_iff]
    exact IsLocalRing.notMem_maximalIdeal.mpr hrΔ_unit
  have h2R : IsUnit (2 : R) := hnat_unit_R 2 (fun h ↦ h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h))
  have h3R : IsUnit (3 : R) := hnat_unit_R 3 (fun h ↦ h3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h))
  obtain ⟨hgood, hcard_min⟩ := good_reduction_card_eq WK hΔ_val h2R h3R
  have hΔ_res_ne : ((WK.integralModel R).map (IsLocalRing.residue R)).Δ ≠ 0 := by
    rw [WeierstrassCurve.map_Δ]
    intro h0
    have hlt : (IsDiscreteValuationRing.maximalIdeal R).valuation K
        (algebraMap R K (WK.integralModel R).Δ) < 1 :=
      (HeightOneSpectrum.valuation_lt_one_iff_mem _ _).mpr
        ((IsLocalRing.residue_eq_zero_iff _).mp h0)
    rw [WeierstrassCurve.integralModel_Δ_eq, hΔ_val] at hlt
    exact lt_irrefl 1 hlt
  have hΔ_zmod_ne : (((WK.integralModel R).map (IsLocalRing.residue R)).map eRes.toRingHom).Δ ≠ 0 := by
    rw [WeierstrassCurve.map_Δ]
    intro h0
    exact hΔ_res_ne (eRes.injective (h0.trans (map_zero eRes).symm))
  have hcard_red : Nat.card ((WK.integralModel R).map (IsLocalRing.residue R)).toAffine.Point =
      Nat.card (reduceCurveModP W p).toAffine.Point := by
    rw [← hmodel_map]
    let W0 := (WK.integralModel R).map (IsLocalRing.residue R)
    let W1 := W0.map eRes.toRingHom
    let fwd : W0.toAffine.Point → W1.toAffine.Point
      | .zero => .zero
      | .some x y h => .some (eRes x) (eRes y) (by
          have h1 := (Affine.equation_iff x y).mp h.1
          have h2 := congrArg eRes h1
          simp only [map_add, map_mul, map_pow] at h2
          exact (Affine.equation_iff_nonsingular_of_Δ_ne_zero hΔ_zmod_ne).mp
            ((Affine.equation_iff _ _).mpr h2))
    let bwd : W1.toAffine.Point → W0.toAffine.Point
      | .zero => .zero
      | .some x y h => .some (eRes.symm x) (eRes.symm y) (by
          have h1 := (Affine.equation_iff x y).mp h.1
          have h2 := congrArg eRes.symm h1
          simp only [map_add, map_mul, map_pow] at h2
          change eRes.symm y ^ 2 + eRes.symm (eRes W0.a₁) * eRes.symm x * eRes.symm y +
            eRes.symm (eRes W0.a₃) * eRes.symm y =
            eRes.symm x ^ 3 + eRes.symm (eRes W0.a₂) * eRes.symm x ^ 2 +
            eRes.symm (eRes W0.a₄) * eRes.symm x + eRes.symm (eRes W0.a₆) at h2
          simp only [RingEquiv.symm_apply_apply] at h2
          exact (Affine.equation_iff_nonsingular_of_Δ_ne_zero hΔ_res_ne).mp
            ((Affine.equation_iff _ _).mpr h2))
    exact Nat.card_congr
      { toFun := fwd
        invFun := bwd
        left_inv := fun P ↦ by cases P with | zero => rfl | some x y h => simp [fwd, bwd]
        right_inv := fun P ↦ by cases P with | zero => rfl | some x y h => simp only [fwd, bwd, RingEquiv.apply_symm_apply] }
  have hEll : (reduceCurveModP W p).IsElliptic := by
    rw [← hmodel_map, WeierstrassCurve.isElliptic_iff, isUnit_iff_ne_zero]
    exact hΔ_zmod_ne
  have hL : ∀ k : ℕ, W.LFunction (p ^ k) = PowerSeries.coeff k (WK.localPowerSeries R) :=
    LFunction_apply_pow W v hp hv'
  have hcard_res : Nat.card (IsLocalRing.ResidueField R) = p := by
    rw [card_residue, hv']
  have h0 : PowerSeries.constantCoeff ((WK.localPolynomial R : PowerSeries ℤ)) = 1 := by
    rw [Polynomial.constantCoeff_coe, localPolynomial_coeff_zero']
  have hmul : (WK.localPolynomial R : PowerSeries ℤ) * WK.localPowerSeries R = 1 :=
    PowerSeries.mul_invOfUnit _ 1 h0
  simp only [WeierstrassCurve.localPolynomial, hgood, ↓reduceIte,
    Polynomial.coe_add, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_mul,
    Polynomial.coe_C, Polynomial.coe_X, Polynomial.coe_pow] at hmul
  obtain ⟨hc0, hc1, hcrec⟩ := coeff_rec_two _ _ _ hmul
  refine ⟨hEll, ?_, ?_, ?_⟩
  · have := hL 0; rwa [pow_zero, hc0] at this
  · have := hL 1
    rw [pow_one, hc1, hcard_res, hcard_min, hcard_red] at this
    exact this
  · intro k
    have hLp : W.LFunction p = PowerSeries.coeff 1 (WK.localPowerSeries R) := by
      have := hL 1; rwa [pow_one] at this
    rw [hL (k + 2), hL (k + 1), hL k, hcrec k, hLp, hc1, hcard_res]

/-- Reduction of the target congruence from all `n` coprime to `M` down to primes `p ∤ M`. -/
lemma LFunction_congr_mod5_of_good_primes (E E' : WeierstrassCurve ℚ) {M : ℕ} (hM : 2 ≤ M)
    (hprimes : ∀ p : ℕ, p.Prime → ¬ p ∣ M →
      (E.LFunction 1 = 1 ∧ E'.LFunction 1 = 1) ∧
      ((5 : ℤ) ∣ E'.LFunction p - E.LFunction p) ∧
      (∀ k : ℕ, E.LFunction (p ^ (k + 2)) =
        E.LFunction p * E.LFunction (p ^ (k + 1)) - (p : ℤ) * E.LFunction (p ^ k)) ∧
      (∀ k : ℕ, E'.LFunction (p ^ (k + 2)) =
        E'.LFunction p * E'.LFunction (p ^ (k + 1)) - (p : ℤ) * E'.LFunction (p ^ k))) :
    ∀ n : ℕ, n.Coprime M → (5 : ℤ) ∣ E'.LFunction n - E.LFunction n := by
  have hpow : ∀ p : ℕ, p.Prime → ¬ p ∣ M → ∀ k : ℕ,
      (5 : ℤ) ∣ E'.LFunction (p ^ k) - E.LFunction (p ^ k) := by
    intro p hp hpM
    obtain ⟨⟨h1, h1'⟩, hap, hrec, hrec'⟩ := hprimes p hp hpM
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      rcases k with _ | _ | k
      · simp [h1, h1']
      · rw [pow_one]; exact hap
      · rw [hrec' k, hrec k]
        have hstep1 := ih (k + 1) (by omega)
        have hstep0 := ih k (by omega)
        have hid : E'.LFunction p * E'.LFunction (p ^ (k + 1)) - (p : ℤ) * E'.LFunction (p ^ k) -
            (E.LFunction p * E.LFunction (p ^ (k + 1)) - (p : ℤ) * E.LFunction (p ^ k)) =
            (E'.LFunction p - E.LFunction p) * E'.LFunction (p ^ (k + 1)) +
            E.LFunction p * (E'.LFunction (p ^ (k + 1)) - E.LFunction (p ^ (k + 1))) -
            (p : ℤ) * (E'.LFunction (p ^ k) - E.LFunction (p ^ k)) := by ring
        rw [hid]
        exact dvd_sub (dvd_add (dvd_mul_of_dvd_left hap _) (dvd_mul_of_dvd_right hstep1 _))
          (dvd_mul_of_dvd_right hstep0 _)
  have hmulE := isMultiplicative_LFunction_rat E
  have hmulE' := isMultiplicative_LFunction_rat E'
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hcop
    rcases eq_or_ne n 0 with rfl | hn0
    · rw [Nat.coprime_zero_left] at hcop; omega
    rcases eq_or_ne n 1 with rfl | hn1
    · rw [hmulE.map_one, hmulE'.map_one, sub_self]; exact dvd_zero 5
    let p := n.minFac
    have hp : p.Prime := Nat.minFac_prime hn1
    have hpn : p ∣ n := Nat.minFac_dvd n
    have hpM : ¬ p ∣ M := fun h ↦ hp.not_dvd_one (hcop ▸ Nat.dvd_gcd hpn h)
    let k := n.factorization p
    have hk_pos : 0 < k := hp.factorization_pos_of_dvd hn0 hpn
    have hpk_dvd : p ^ k ∣ n := Nat.ordProj_dvd n p
    let m := n / p ^ k
    have hn_eq : n = p ^ k * m := (Nat.mul_div_cancel' hpk_dvd).symm
    have hpm_cop : (p ^ k).Coprime m := by
      have hndvd : ¬ p ∣ m := by
        intro hpm
        have hdvd : p ^ (k + 1) ∣ n := by
          rw [hn_eq, pow_succ]; exact mul_dvd_mul_left (p ^ k) hpm
        have hle := (hp.pow_dvd_iff_le_factorization hn0).mp hdvd
        omega
      exact (hp.coprime_iff_not_dvd.mpr hndvd).pow_left k
    have hm_lt : m < n := by
      have h1 : 1 < p ^ k := Nat.one_lt_pow hk_pos.ne' hp.one_lt
      have hm_pos : 0 < m := by
        rcases Nat.eq_zero_or_pos m with hm0 | hmpos
        · rw [hm0, mul_zero] at hn_eq; exact absurd hn_eq hn0
        · exact hmpos
      calc m = 1 * m := (one_mul m).symm
        _ < p ^ k * m := Nat.mul_lt_mul_of_pos_right h1 hm_pos
        _ = n := hn_eq.symm
    have hm_cop : m.Coprime M := by
      rw [hn_eq] at hcop
      exact (Nat.coprime_mul_iff_left.mp hcop).2
    have h5pk := hpow p hp hpM k
    have h5m := ih m hm_lt hm_cop
    rw [hn_eq, hmulE'.map_mul_of_coprime hpm_cop, hmulE.map_mul_of_coprime hpm_cop]
    have hid : E'.LFunction (p ^ k) * E'.LFunction m - E.LFunction (p ^ k) * E.LFunction m =
        (E'.LFunction (p ^ k) - E.LFunction (p ^ k)) * E'.LFunction m +
        E.LFunction (p ^ k) * (E'.LFunction m - E.LFunction m) := by ring
    rw [hid]
    exact dvd_add (dvd_mul_of_dvd_left h5pk _) (dvd_mul_of_dvd_right h5m _)

end LFunctionGoodPrimes

end Mod5Sec1

-- ============================================================================
-- Section 2: 5-torsion finiteness/nontriviality and Galois splitting field with Frobenius lift
-- ============================================================================

namespace Mod5Sec23

open WeierstrassCurve IsDedekindDomain NumberField Polynomial
open scoped Classical Pointwise

section FiveTorsionCharZero

/-- Short Weierstrass elliptic curve over an algebraically closed field of char 0 has
    finite and nontrivial 5-torsion. -/
lemma short_fiveTorsion_finite_and_nontrivial {Ω : Type*} [Field Ω] [CharZero Ω] [IsAlgClosed Ω]
    (E : WeierstrassCurve.Affine Ω) [E.IsElliptic]
    (ha₁ : E.a₁ = 0) (ha₂ : E.a₂ = 0) (ha₃ : E.a₃ = 0) :
    Finite (nsmulAddMonoidHom (α := E.Point) 5).ker ∧
    ∃ P : E.Point, P ≠ 0 ∧ 5 • P = 0 := by
  let A : Ω := E.a₄
  let B : Ω := E.a₆
  have hΔ_eq : E.Δ = -16 * (4 * A ^ 3 + 27 * B ^ 2) := by
    unfold WeierstrassCurve.Δ WeierstrassCurve.b₂ WeierstrassCurve.b₄
      WeierstrassCurve.b₆ WeierstrassCurve.b₈
    simp only [ha₁, ha₂, ha₃, A, B]; ring
  have h4A27B : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 := by
    intro h0
    have hΔ0 : E.Δ = 0 := by rw [hΔ_eq, h0, mul_zero]
    exact E.isUnit_Δ.ne_zero hΔ0
  let fp : Polynomial Ω := X ^ 3 + C A * X + C B
  let gp : Polynomial Ω := C 3 * X ^ 2 + C A
  let psi3p : Polynomial Ω := C 3 * X ^ 4 + C (6 * A) * X ^ 2 + C (12 * B) * X - C (A ^ 2)
  let P5p : Polynomial Ω := psi3p ^ 3 - C 32 * gp * fp ^ 2 * psi3p + C 256 * fp ^ 4
  have heval_f : ∀ x : Ω, fp.eval x = x ^ 3 + A * x + B := fun x ↦ by simp [fp]
  have heval_g : ∀ x : Ω, gp.eval x = 3 * x ^ 2 + A := fun x ↦ by simp [gp]
  have heval_psi3 : ∀ x : Ω, psi3p.eval x = 3 * x ^ 4 + 6 * A * x ^ 2 + 12 * B * x - A ^ 2 :=
    fun x ↦ by simp [psi3p]
  have heval_P5 : ∀ x : Ω, P5p.eval x =
      (psi3p.eval x) ^ 3 - 32 * gp.eval x * (fp.eval x) ^ 2 * psi3p.eval x +
        256 * (fp.eval x) ^ 4 := fun x ↦ by
    simp [P5p]
  have hP5_coeff12 : P5p.coeff 12 = -5 := by
    have hrem : (P5p - C (-5) * X ^ 12).natDegree < 12 := by
      have hdecomp : P5p - C (-5) * X ^ 12 =
          (C (6 * A) * X ^ 2 + C (12 * B) * X - C (A ^ 2)) *
            (psi3p ^ 2 + psi3p * (C 3 * X ^ 4) + (C 3 * X ^ 4) ^ 2) -
          C 32 * (gp * fp ^ 2 * psi3p - C 9 * X ^ 12) +
          C 256 * (fp ^ 4 - X ^ 12) := by
        have h1 : psi3p - C 3 * X ^ 4 = C (6 * A) * X ^ 2 + C (12 * B) * X - C (A ^ 2) := by
          unfold psi3p; ring
        have h2 : psi3p ^ 3 - C 27 * X ^ 12 =
            (psi3p - C 3 * X ^ 4) * (psi3p ^ 2 + psi3p * (C 3 * X ^ 4) + (C 3 * X ^ 4) ^ 2) := by
          have : (C (3 : Ω) * X ^ 4) ^ 3 = C (27 : Ω) * X ^ 12 := by
            rw [mul_pow, ← pow_mul, ← map_pow]; norm_num
          rw [← this]; ring
        have h3 : C (27 : Ω) * X ^ 12 - C 32 * (C 9 * X ^ 12) + C 256 * X ^ 12 = C (-5) * X ^ 12 := by
          have : (C (27 : Ω) - C 32 * C 9 + C 256) = C (-5) := by
            simp only [← map_mul, ← map_sub, ← map_add]; norm_num
          linear_combination this * X ^ 12
        unfold P5p
        rw [← h1]
        linear_combination h2 + h3
      have hdeg_f : fp.natDegree ≤ 3 := by unfold fp; compute_degree!
      have hdeg_g : gp.natDegree ≤ 2 := by unfold gp; compute_degree!
      have hdeg_p3 : psi3p.natDegree ≤ 4 := by unfold psi3p; compute_degree!
      have hdeg_p3_sub : (C (6 * A) * X ^ 2 + C (12 * B) * X - C (A ^ 2)).natDegree ≤ 2 := by
        compute_degree!
      have hdeg_f_sub : (fp - X ^ 3).natDegree ≤ 1 := by
        have : fp - X ^ 3 = C A * X + C B := by unfold fp; ring
        rw [this]; compute_degree!
      have hdeg_g_sub : (gp - C 3 * X ^ 2).natDegree ≤ 0 := by
        have : gp - C 3 * X ^ 2 = C A := by unfold gp; ring
        rw [this]; compute_degree!
      have hdeg_c3x4 : (C (3 : Ω) * X ^ 4).natDegree ≤ 4 := by compute_degree!
      have hdeg_c3x2 : (C (3 : Ω) * X ^ 2).natDegree ≤ 2 := by compute_degree!
      have hdeg_sq : (psi3p ^ 2 + psi3p * (C 3 * X ^ 4) + (C 3 * X ^ 4) ^ 2).natDegree ≤ 8 := by
        refine (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ?_ ?_)) ?_)
        · exact (natDegree_pow_le).trans (by omega)
        · exact (natDegree_mul_le).trans (by omega)
        · exact (natDegree_pow_le).trans (by omega)
      have hdeg_t1 : ((C (6 * A) * X ^ 2 + C (12 * B) * X - C (A ^ 2)) *
          (psi3p ^ 2 + psi3p * (C 3 * X ^ 4) + (C 3 * X ^ 4) ^ 2)).natDegree ≤ 10 :=
        (natDegree_mul_le).trans (by omega)
      have hdeg_f2 : (fp ^ 2).natDegree ≤ 6 := (natDegree_pow_le).trans (by omega)
      have hdeg_f2_sub : (fp ^ 2 - X ^ 6).natDegree ≤ 4 := by
        have : fp ^ 2 - X ^ 6 = (fp - X ^ 3) * (fp + X ^ 3) := by ring
        rw [this]
        have hadd : (fp + X ^ 3).natDegree ≤ 3 :=
          (natDegree_add_le _ _).trans (max_le hdeg_f (by compute_degree!))
        exact (natDegree_mul_le).trans (by omega)
      have hdeg_f4_sub : (fp ^ 4 - X ^ 12).natDegree ≤ 10 := by
        have : fp ^ 4 - X ^ 12 = (fp ^ 2 - X ^ 6) * (fp ^ 2 + X ^ 6) := by ring
        rw [this]
        have hadd : (fp ^ 2 + X ^ 6).natDegree ≤ 6 :=
          (natDegree_add_le _ _).trans (max_le hdeg_f2 (by compute_degree!))
        exact (natDegree_mul_le).trans (by omega)
      have hdeg_t2 : (gp * fp ^ 2 * psi3p - C 9 * X ^ 12).natDegree ≤ 10 := by
        have h9 : C (9 : Ω) * X ^ 12 = (C 3 * X ^ 2) * X ^ 6 * (C 3 * X ^ 4) := by
          have : C (9 : Ω) = C 3 * C 3 := by rw [← map_mul]; norm_num
          rw [this]; ring
        have hid : gp * fp ^ 2 * psi3p - C 9 * X ^ 12 =
            (gp - C 3 * X ^ 2) * fp ^ 2 * psi3p +
            (C 3 * X ^ 2) * (fp ^ 2 - X ^ 6) * psi3p +
            (C 3 * X ^ 2) * X ^ 6 * (psi3p - C 3 * X ^ 4) := by
          rw [h9]; ring
        rw [hid]
        have h1 : ((gp - C 3 * X ^ 2) * fp ^ 2 * psi3p).natDegree ≤ 10 :=
          (natDegree_mul_le).trans (by have := natDegree_mul_le (p := gp - C 3 * X ^ 2) (q := fp ^ 2); omega)
        have h2 : ((C (3 : Ω) * X ^ 2) * (fp ^ 2 - X ^ 6) * psi3p).natDegree ≤ 10 :=
          (natDegree_mul_le).trans (by have := natDegree_mul_le (p := C (3 : Ω) * X ^ 2) (q := fp ^ 2 - X ^ 6); omega)
        have h3 : ((C (3 : Ω) * X ^ 2) * X ^ 6 * (psi3p - C 3 * X ^ 4)).natDegree ≤ 10 := by
          have hsub' : psi3p - C 3 * X ^ 4 = C (6 * A) * X ^ 2 + C (12 * B) * X - C (A ^ 2) := by
            unfold psi3p; ring
          have ha : ((C (3 : Ω) * X ^ 2) * X ^ 6).natDegree ≤ 8 := by compute_degree!
          rw [hsub']
          exact (natDegree_mul_le).trans (by omega)
        exact (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le h1 h2)) h3)
      have hdeg_all : (P5p - C (-5) * X ^ 12).natDegree ≤ 10 := by
        rw [hdecomp]
        refine (natDegree_add_le _ _).trans (max_le ((natDegree_sub_le _ _).trans (max_le hdeg_t1 ?_)) ?_)
        · exact (natDegree_C_mul_le _ _).trans hdeg_t2
        · exact (natDegree_C_mul_le _ _).trans hdeg_f4_sub
      omega
    have hcoeff_rem : (P5p - C (-5) * X ^ 12).coeff 12 = 0 :=
      coeff_eq_zero_of_natDegree_lt hrem
    rw [coeff_sub, coeff_C_mul_X_pow, if_pos rfl] at hcoeff_rem
    exact sub_eq_zero.mp hcoeff_rem
  have hP5_ne : P5p ≠ 0 := by
    intro h0; rw [h0, coeff_zero] at hP5_coeff12; norm_num at hP5_coeff12
  have hP5_deg : 12 ≤ P5p.natDegree := le_natDegree_of_ne_zero (by rw [hP5_coeff12]; norm_num)
  have hnegY : ∀ x y : Ω, E.negY x y = -y := fun x y ↦ by
    unfold Affine.negY; simp [ha₁, ha₃]
  have hEq_iff : ∀ x y : Ω, E.Equation x y ↔ y ^ 2 = fp.eval x := fun x y ↦ by
    rw [Affine.equation_iff, heval_f]; simp [ha₁, ha₂, ha₃, A, B]
  have h5_iff : ∀ (x y : Ω) (h : E.Nonsingular x y),
      5 • (Affine.Point.some x y h) = 0 ↔ P5p.eval x = 0 := by
    intro x y h
    have hy2 : y ^ 2 = fp.eval x := (hEq_iff x y).mp h.1
    have hP_ne0 : Affine.Point.some x y h ≠ 0 := Affine.Point.some_ne_zero h
    have hP5_no_bad : P5p.eval x = 0 → fp.eval x ≠ 0 ∧ psi3p.eval x ≠ 0 := by
      intro h50
      have hfp_ne : fp.eval x ≠ 0 := by
        intro hf0
        have hp3_0 : psi3p.eval x = 0 := by
          rw [heval_P5, hf0] at h50
          have : psi3p.eval x ^ 3 = 0 := by linear_combination h50
          exact eq_zero_of_pow_eq_zero this
        have hg0 : gp.eval x = 0 := by
          have hid : psi3p.eval x = 12 * x * fp.eval x - (gp.eval x) ^ 2 := by
            rw [heval_psi3, heval_f, heval_g]; ring
          rw [hp3_0, hf0] at hid
          have : gp.eval x ^ 2 = 0 := by linear_combination hid
          exact eq_zero_of_pow_eq_zero this
        have hbz : (27 * B - 18 * A * x) * fp.eval x +
            (6 * A * x ^ 2 - 9 * B * x + 4 * A ^ 2) * gp.eval x = 4 * A ^ 3 + 27 * B ^ 2 := by
          rw [heval_f, heval_g]; ring
        rw [hf0, hg0] at hbz
        exact h4A27B (by linear_combination -hbz)
      have hp3_ne : psi3p.eval x ≠ 0 := by
        intro hp30
        rw [heval_P5, hp30] at h50
        have : (fp.eval x) ^ 4 = 0 := by linear_combination h50 / 256
        exact hfp_ne (eq_zero_of_pow_eq_zero this)
      exact ⟨hfp_ne, hp3_ne⟩
    have h23_eq : ∀ (hy0 : y ≠ 0) (hp30 : psi3p.eval x ≠ 0),
        ∃ (x2 y2 x3 y3 : Ω) (h2 : E.Nonsingular x2 y2) (h3 : E.Nonsingular x3 y3),
          (2 : ℕ) • Affine.Point.some x y h = Affine.Point.some x2 y2 h2 ∧
          (3 : ℕ) • Affine.Point.some x y h = Affine.Point.some x3 y3 h3 ∧
          (4 * fp.eval x) ^ 3 * (x2 - x) ^ 2 * (x3 - x2) = P5p.eval x ∧
          x2 - x = -psi3p.eval x / (4 * fp.eval x) := by
      intro hy0 hp30
      have hf0 : fp.eval x ≠ 0 := by rw [← hy2]; exact pow_ne_zero 2 hy0
      have h2y0 : 2 * y ≠ 0 := mul_ne_zero (by norm_num) hy0
      have hnot_neg : ¬(x = x ∧ y = E.negY x y) := by
        rintro ⟨-, hyn⟩; rw [hnegY] at hyn; exact h2y0 (by linear_combination hyn)
      have h2P : (2 : ℕ) • Affine.Point.some x y h =
          Affine.Point.some _ _ (Affine.nonsingular_add h h hnot_neg) := by
        rw [two_nsmul, Affine.Point.add_some hnot_neg]
      set lam2 := E.slope x x y y
      have hlam2 : lam2 = gp.eval x / (2 * y) := by
        unfold lam2 Affine.slope
        rw [if_pos rfl, if_neg (fun hyn ↦ hnot_neg ⟨rfl, hyn⟩), hnegY, heval_g]
        simp only [ha₁, ha₂, A]
        congr 1 <;> ring
      set x2 := E.addX x x lam2
      set y2 := E.addY x x y lam2
      have hx2 : x2 = lam2 ^ 2 - 2 * x := by
        unfold x2 Affine.addX; simp only [ha₁, ha₂]; ring
      have hy2' : y2 = -lam2 * (x2 - x) - y := by
        unfold y2 Affine.addY Affine.negAddY Affine.negY; simp only [ha₁, ha₃]; ring
      have hx2_sub : x2 - x = -psi3p.eval x / (4 * fp.eval x) := by
        rw [hx2, hlam2, div_pow, show (2 * y) ^ 2 = 4 * fp.eval x by rw [← hy2]; ring]
        have h4f : 4 * fp.eval x ≠ 0 := mul_ne_zero (by norm_num) hf0
        rw [eq_div_iff h4f, sub_mul, sub_mul, div_mul_cancel₀ _ h4f, heval_g, heval_f, heval_psi3]
        ring
      have hx2_ne : x2 ≠ x := by
        intro heq
        have h0 : -psi3p.eval x / (4 * fp.eval x) = 0 := by rw [← hx2_sub, heq, sub_self]
        have h4f : 4 * fp.eval x ≠ 0 := mul_ne_zero (by norm_num) hf0
        exact hp30 (by have := (div_eq_zero_iff.mp h0).resolve_right h4f; linear_combination -this)
      have hnot_neg12 : ¬(x2 = x ∧ y2 = E.negY x y) := fun hc ↦ hx2_ne hc.1
      have h3P : (3 : ℕ) • Affine.Point.some x y h =
          Affine.Point.some _ _ (Affine.nonsingular_add (Affine.nonsingular_add h h hnot_neg) h hnot_neg12) := by
        rw [show (3 : ℕ) • Affine.Point.some x y h = (2 : ℕ) • Affine.Point.some x y h + Affine.Point.some x y h by
          rw [succ_nsmul], h2P, Affine.Point.add_some hnot_neg12]
      set lam12 := E.slope x2 x y2 y
      have hdx : x2 - x ≠ 0 := sub_ne_zero.mpr hx2_ne
      have hlam12 : lam12 = -lam2 - 2 * y / (x2 - x) := by
        unfold lam12 Affine.slope
        rw [if_neg hx2_ne, hy2', div_eq_iff hdx, sub_mul, div_mul_cancel₀ _ hdx]
        ring
      set x3 := E.addX x2 x lam12
      have hx3 : x3 = lam12 ^ 2 - x2 - x := by
        unfold x3 Affine.addX; simp only [ha₁, ha₂]; ring
      have h4f : 4 * fp.eval x ≠ 0 := mul_ne_zero (by norm_num) hf0
      have hx3_sub : (4 * fp.eval x) ^ 3 * (x2 - x) ^ 2 * (x3 - x2) = P5p.eval x := by
        have h1 : (x2 - x) ^ 2 * (x3 - x2) =
            2 * gp.eval x * (x2 - x) + 4 * fp.eval x - (x2 - x) ^ 3 := by
          rw [hx3, hlam12]
          have hlam2_sq : lam2 ^ 2 = x2 + 2 * x := by rw [hx2]; ring
          have h2ylam2 : 2 * y * lam2 = gp.eval x := by rw [hlam2, mul_div_cancel₀ _ h2y0]
          have htmp : (-lam2 - 2 * y / (x2 - x)) ^ 2 - x2 - x - x2 =
              (lam2 ^ 2 - 2 * x2 - x) + 4 * y * lam2 / (x2 - x) + 4 * y ^ 2 / (x2 - x) ^ 2 := by
            field_simp [hdx]; ring
          rw [htmp, hlam2_sq, show 4 * y * lam2 = 2 * (2 * y * lam2) by ring, h2ylam2, hy2]
          have hc1 : (x2 - x) ^ 2 * (2 * gp.eval x / (x2 - x)) = 2 * gp.eval x * (x2 - x) := by
            calc (x2 - x) ^ 2 * (2 * gp.eval x / (x2 - x))
                = (x2 - x) * (2 * gp.eval x / (x2 - x) * (x2 - x)) := by ring
              _ = (x2 - x) * (2 * gp.eval x) := by rw [div_mul_cancel₀ _ hdx]
              _ = 2 * gp.eval x * (x2 - x) := by ring
          have hc2 : (x2 - x) ^ 2 * (4 * fp.eval x / (x2 - x) ^ 2) = 4 * fp.eval x := by
            rw [mul_comm, div_mul_cancel₀ _ (pow_ne_zero 2 hdx)]
          rw [mul_add, mul_add, hc1, hc2]; ring
        rw [mul_assoc, h1, hx2_sub, heval_P5]
        have hc3 : (4 * fp.eval x) ^ 3 * (2 * gp.eval x * (-psi3p.eval x / (4 * fp.eval x))) =
            -2 * gp.eval x * psi3p.eval x * (4 * fp.eval x) ^ 2 := by
          calc (4 * fp.eval x) ^ 3 * (2 * gp.eval x * (-psi3p.eval x / (4 * fp.eval x)))
              = (4 * fp.eval x) ^ 2 * (2 * gp.eval x) * (-psi3p.eval x / (4 * fp.eval x) * (4 * fp.eval x)) := by ring
            _ = (4 * fp.eval x) ^ 2 * (2 * gp.eval x) * (-psi3p.eval x) := by rw [div_mul_cancel₀ _ h4f]
            _ = -2 * gp.eval x * psi3p.eval x * (4 * fp.eval x) ^ 2 := by ring
        have hc4 : (4 * fp.eval x) ^ 3 * (-psi3p.eval x / (4 * fp.eval x)) ^ 3 = -(psi3p.eval x) ^ 3 := by
          rw [div_pow, mul_comm, div_mul_cancel₀ _ (pow_ne_zero 3 h4f)]; ring
        rw [mul_sub, mul_add, hc3, hc4]; ring
      exact ⟨x2, y2, x3, E.addY x2 x y2 lam12, _, _, h2P, h3P, hx3_sub, hx2_sub⟩
    constructor
    · intro h5
      have hy0 : y ≠ 0 := by
        intro hy0'
        have h2zero : (2 : ℕ) • Affine.Point.some x y h = 0 := by
          rw [two_nsmul, Affine.Point.add_of_Y_eq rfl (by rw [hnegY, hy0', neg_zero])]
        have hP0 : Affine.Point.some x y h = 0 := by
          have : (5 : ℕ) • Affine.Point.some x y h =
              (2 : ℕ) • ((2 : ℕ) • Affine.Point.some x y h) + Affine.Point.some x y h := by abel
          rw [h5, h2zero, smul_zero, zero_add] at this
          exact this.symm
        exact hP_ne0 hP0
      have hp30 : psi3p.eval x ≠ 0 := by
        intro hp30'
        have hf0 : fp.eval x ≠ 0 := by rw [← hy2]; exact pow_ne_zero 2 hy0
        have h2y0 : 2 * y ≠ 0 := mul_ne_zero (by norm_num) hy0
        have hnot_neg : ¬(x = x ∧ y = E.negY x y) := by
          rintro ⟨-, hyn⟩; rw [hnegY] at hyn; exact h2y0 (by linear_combination hyn)
        have h2P : (2 : ℕ) • Affine.Point.some x y h =
            Affine.Point.some (E.addX x x (E.slope x x y y)) (E.addY x x y (E.slope x x y y))
              (Affine.nonsingular_add h h hnot_neg) := by
          rw [two_nsmul, Affine.Point.add_some hnot_neg]
        have hx2_eq_x : E.addX x x (E.slope x x y y) = x := by
          have hlam2 : E.slope x x y y = gp.eval x / (2 * y) := by
            unfold Affine.slope
            rw [if_pos rfl, if_neg (fun hyn ↦ hnot_neg ⟨rfl, hyn⟩), hnegY, heval_g]
            simp only [ha₁, ha₂, A]; congr 1 <;> ring
          have hx2 : E.addX x x (E.slope x x y y) = (gp.eval x / (2 * y)) ^ 2 - 2 * x := by
            unfold Affine.addX; rw [hlam2]; simp only [ha₁, ha₂]; ring
          have h4f : 4 * fp.eval x ≠ 0 := mul_ne_zero (by norm_num) hf0
          have hdiff : E.addX x x (E.slope x x y y) - x = -psi3p.eval x / (4 * fp.eval x) := by
            rw [hx2, div_pow, show (2 * y) ^ 2 = 4 * fp.eval x by rw [← hy2]; ring]
            rw [eq_div_iff h4f, sub_mul, sub_mul, div_mul_cancel₀ _ h4f, heval_g, heval_f, heval_psi3]
            ring
          rw [hp30', neg_zero, zero_div] at hdiff
          exact sub_eq_zero.mp hdiff
        have h2P_eq : (2 : ℕ) • Affine.Point.some x y h = Affine.Point.some x y h ∨
            (2 : ℕ) • Affine.Point.some x y h = -Affine.Point.some x y h := by
          rw [h2P, Affine.Point.neg_some]
          have heq1 := (hEq_iff _ _).mp (Affine.nonsingular_add h h hnot_neg).1
          rw [hx2_eq_x, ← hy2] at heq1
          rcases sq_eq_sq_iff_eq_or_eq_neg.mp heq1 with hy_eq | hy_neg
          · left; simp only [Affine.Point.some.injEq]; exact ⟨hx2_eq_x, hy_eq⟩
          · right; simp only [Affine.Point.some.injEq, hnegY]; exact ⟨hx2_eq_x, hy_neg⟩
        rcases h2P_eq with h21 | h2neg
        · exact hP_ne0 (by
            have hsub : (2 : ℕ) • Affine.Point.some x y h - Affine.Point.some x y h =
                Affine.Point.some x y h := by abel
            rw [h21, sub_self] at hsub; exact hsub.symm)
        · have h3zero : (3 : ℕ) • Affine.Point.some x y h = 0 := by
            have hsum : (3 : ℕ) • Affine.Point.some x y h =
                (2 : ℕ) • Affine.Point.some x y h + Affine.Point.some x y h := by abel
            rw [hsum, h2neg, neg_add_cancel]
          have h2zero : (2 : ℕ) • Affine.Point.some x y h = 0 := by
            have hsum : (5 : ℕ) • Affine.Point.some x y h =
                (3 : ℕ) • Affine.Point.some x y h + (2 : ℕ) • Affine.Point.some x y h := by abel
            rw [h5, h3zero, zero_add] at hsum; exact hsum.symm
          rw [h2P] at h2zero; cases h2zero
      obtain ⟨x2, y2, x3, y3, h2, h3, h2P, h3P, hx3_sub, _⟩ := h23_eq hy0 hp30
      have h3eq_neg2 : (3 : ℕ) • Affine.Point.some x y h = -((2 : ℕ) • Affine.Point.some x y h) := by
        rw [eq_neg_iff_add_eq_zero]
        have hsum : (3 : ℕ) • Affine.Point.some x y h + (2 : ℕ) • Affine.Point.some x y h =
            (5 : ℕ) • Affine.Point.some x y h := by abel
        rw [hsum, h5]
      rw [h3P, h2P, Affine.Point.neg_some, Affine.Point.some.injEq] at h3eq_neg2
      rw [← hx3_sub, h3eq_neg2.1, sub_self, mul_zero]
    · intro h50
      obtain ⟨hf0, hp30⟩ := hP5_no_bad h50
      have hy0 : y ≠ 0 := fun hy0' ↦ hf0 (by rw [← hy2, hy0']; norm_num)
      obtain ⟨x2, y2, x3, y3, h2, h3, h2P, h3P, hx3_sub, hx2_sub⟩ := h23_eq hy0 hp30
      have h4f : 4 * fp.eval x ≠ 0 := mul_ne_zero (by norm_num) hf0
      have hdx : x2 - x ≠ 0 := by
        rw [hx2_sub]; exact div_ne_zero (neg_ne_zero.mpr hp30) h4f
      have hx32 : x3 = x2 := by
        rw [h50] at hx3_sub
        have h0 := (mul_eq_zero.mp hx3_sub).resolve_left (mul_ne_zero (pow_ne_zero 3 h4f) (pow_ne_zero 2 hdx))
        exact sub_eq_zero.mp h0
      have h32 : (3 : ℕ) • Affine.Point.some x y h = (2 : ℕ) • Affine.Point.some x y h ∨
          (3 : ℕ) • Affine.Point.some x y h = -((2 : ℕ) • Affine.Point.some x y h) := by
        rw [h3P, h2P, Affine.Point.neg_some]
        have heq3 := (hEq_iff _ _).mp h3.1
        have heq2 := (hEq_iff _ _).mp h2.1
        rw [hx32, ← heq2] at heq3
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp heq3 with hy_eq | hy_neg
        · left; simp only [Affine.Point.some.injEq]; exact ⟨hx32, hy_eq⟩
        · right; simp only [Affine.Point.some.injEq, hnegY]; exact ⟨hx32, hy_neg⟩
      rcases h32 with h3eq2 | h3neg2
      · exfalso; apply hP_ne0
        have hsub : (3 : ℕ) • Affine.Point.some x y h - (2 : ℕ) • Affine.Point.some x y h =
            Affine.Point.some x y h := by abel
        rw [h3eq2, sub_self] at hsub; exact hsub.symm
      · have hsum : (5 : ℕ) • Affine.Point.some x y h =
            (3 : ℕ) • Affine.Point.some x y h + (2 : ℕ) • Affine.Point.some x y h := by abel
        rw [hsum, h3neg2, neg_add_cancel]
  constructor
  · let f : (nsmulAddMonoidHom (α := E.Point) 5).ker →
        Option {p : Ω × Ω // p.1 ∈ P5p.roots ∧ p.2 ^ 2 = fp.eval p.1} := fun P ↦
      match hP : P.1 with
      | .zero => none
      | .some x y h => some ⟨(x, y), by
          have h5 : 5 • Affine.Point.some x y h = 0 := by
            have := P.2; rw [AddMonoidHom.mem_ker, nsmulAddMonoidHom_apply, hP] at this; exact this
          exact ⟨(mem_roots hP5_ne).mpr ((h5_iff x y h).mp h5), (hEq_iff x y).mp h.1⟩⟩
    have hf_inj : Function.Injective f := by
      rintro ⟨P₁, hP₁⟩ ⟨P₂, hP₂⟩ heq
      apply Subtype.ext
      rcases P₁ with _ | ⟨x₁, y₁, hs₁⟩ <;> rcases P₂ with _ | ⟨x₂, y₂, hs₂⟩
      · rfl
      · simp [f] at heq
      · simp [f] at heq
      · simp only [f, Option.some.injEq, Subtype.mk.injEq, Prod.mk.injEq] at heq
        rcases heq with ⟨rfl, rfl⟩; rfl
    have hfin_dom : Finite {p : Ω × Ω // p.1 ∈ P5p.roots ∧ p.2 ^ 2 = fp.eval p.1} := by
      have hsub : {p : Ω × Ω // p.1 ∈ P5p.roots ∧ p.2 ^ 2 = fp.eval p.1} ≃
          Σ x : P5p.roots.toFinset, {y : Ω // y ^ 2 = fp.eval x.1} :=
        { toFun := fun ⟨⟨x, y⟩, hx, hy⟩ ↦ ⟨⟨x, Multiset.mem_toFinset.mpr hx⟩, ⟨y, hy⟩⟩
          invFun := fun ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ ↦ ⟨(x, y), Multiset.mem_toFinset.mp hx, hy⟩
          left_inv := fun ⟨⟨_, _⟩, _, _⟩ ↦ rfl
          right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl }
      have hfin_y : ∀ x : P5p.roots.toFinset, Finite {y : Ω // y ^ 2 = fp.eval x.1} := by
        intro x
        have hpoly_ne : (X ^ 2 - C (fp.eval x.1) : Polynomial Ω) ≠ 0 := by
          intro h0
          have := congrArg (fun q ↦ q.coeff 2) h0
          simp [coeff_X_pow] at this
        have hinj : Function.Injective (fun y : {y : Ω // y ^ 2 = fp.eval x.1} ↦
            (⟨y.1, Multiset.mem_toFinset.mpr ((mem_roots hpoly_ne).mpr (by
              simp [IsRoot.def, y.2]))⟩ : (X ^ 2 - C (fp.eval x.1) : Polynomial Ω).roots.toFinset)) := by
          intro a b hab; exact Subtype.ext (congrArg (fun z : (X ^ 2 - C (fp.eval x.1) : Polynomial Ω).roots.toFinset ↦ z.1) hab)
        exact Finite.of_injective _ hinj
      exact Finite.of_equiv _ hsub.symm
    exact Finite.of_injective f hf_inj
  · obtain ⟨x₀, hx₀⟩ := IsAlgClosed.exists_root P5p (by
      intro h0
      have hdeg0 : P5p.natDegree = 0 := by rw [Polynomial.natDegree, h0]; rfl
      omega)
    have hx₀_eval : P5p.eval x₀ = 0 := hx₀
    obtain ⟨y₀, hy₀⟩ := IsAlgClosed.exists_root (X ^ 2 - C (fp.eval x₀) : Polynomial Ω) (by
      have hdeg : (X ^ 2 - C (fp.eval x₀) : Polynomial Ω).degree = 2 := by
        rw [degree_sub_eq_left_of_degree_lt]
        · rw [degree_X_pow]; rfl
        · exact lt_of_le_of_lt degree_C_le (by rw [degree_X_pow]; decide)
      rw [hdeg]; decide)
    have hy₀_sq : y₀ ^ 2 = fp.eval x₀ := by
      rw [IsRoot.def, eval_sub, eval_pow, eval_X, eval_C] at hy₀
      exact sub_eq_zero.mp hy₀
    have hns : E.Nonsingular x₀ y₀ :=
      (Affine.equation_iff_nonsingular_of_Δ_ne_zero E.isUnit_Δ.ne_zero).mp
        ((hEq_iff x₀ y₀).mpr hy₀_sq)
    exact ⟨Affine.Point.some x₀ y₀ hns, Affine.Point.some_ne_zero hns, (h5_iff x₀ y₀ hns).mpr hx₀_eval⟩

end FiveTorsionCharZero

section SplittingFieldAndFrob

/-- Given a finite set `S ⊂ AlgebraicClosure ℚ` and a prime `p`, construct a finite Galois subfield
    `L ⊂ AlgebraicClosure ℚ` containing `S`, a maximal ideal `P` of `𝓞 L` lying over `pℤ`,
    and a Galois automorphism `σ̃ : Field.absoluteGaloisGroup ℚ` stabilizing `L` and `P`
    whose action on `𝓞 L ⧸ P` is the `p`-th power Frobenius. -/
lemma exists_splittingField_and_frob (S : Set (AlgebraicClosure ℚ)) (hS : S.Finite)
    {p : ℕ} (hp : p.Prime) :
    ∃ (L : IntermediateField ℚ (AlgebraicClosure ℚ))
      (_ : FiniteDimensional ℚ L) (_ : IsGalois ℚ L)
      (P : Ideal (𝓞 L)) (_ : P.IsMaximal) (_ : P.LiesOver (Ideal.span {(p : ℤ)}))
      (σL : L ≃ₐ[ℚ] L) (σ : Field.absoluteGaloisGroup ℚ),
      S ⊆ L ∧
      (∀ x : L, σ.toAlgHom x.1 = (σL x).1) ∧
      (∀ x : 𝓞 L, IsIntegral ℤ (σL x.1)) ∧
      (∀ x : 𝓞 L, x ∈ P ↔ (⟨σL x.1, x.2.map σL.toAlgHom⟩ : 𝓞 L) ∈ P) ∧
      (∀ x : 𝓞 L, Ideal.Quotient.mk P ⟨σL x.1, x.2.map σL.toAlgHom⟩ =
          (Ideal.Quotient.mk P x) ^ p) := by
  have : Fact p.Prime := ⟨hp⟩
  have : Finite S := hS.to_subtype
  let K0 : IntermediateField ℚ (AlgebraicClosure ℚ) := IntermediateField.adjoin ℚ S
  have hK0_fd : FiniteDimensional ℚ K0 :=
    IntermediateField.finiteDimensional_adjoin (fun x _ ↦
      ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic x).isIntegral)
  let L : IntermediateField ℚ (AlgebraicClosure ℚ) :=
    IntermediateField.normalClosure ℚ K0 (AlgebraicClosure ℚ)
  have hS_sub : S ⊆ L := fun x hx ↦
    IntermediateField.le_normalClosure (K := K0) (IntermediateField.subset_adjoin ℚ S hx)
  have hL_fd : FiniteDimensional ℚ L := inferInstance
  have : Algebra.IsAlgebraic ℚ (AlgebraicClosure ℚ) := AlgebraicClosure.isAlgebraic ℚ
  have : Normal ℚ (AlgebraicClosure ℚ) := ⟨fun _ ↦ IsAlgClosed.splits _⟩
  have hL_norm : Normal ℚ L := normalClosure.normal ℚ K0 (AlgebraicClosure ℚ)
  have hL_gal : IsGalois ℚ L := {}
  have hL_nf : NumberField L := { to_finiteDimensional := hL_fd }
  let pZ : Ideal ℤ := Ideal.span {(p : ℤ)}
  have hpZ_max : pZ.IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.mp hp).irreducible
  obtain ⟨P, hP_max, hP_over⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral
    (S := 𝓞 L) pZ (by
      intro z hz
      rw [RingHom.mem_ker] at hz
      have h0 : z = 0 := by
        have h1 : (z : 𝓞 L) = 0 := by rwa [eq_intCast] at hz
        exact Int.cast_eq_zero.mp h1
      rw [h0]; exact Ideal.zero_mem pZ)
  have hP_lies : P.LiesOver pZ := ⟨hP_over.symm⟩
  let _ : Field (𝓞 L ⧸ P) := Ideal.Quotient.field P
  let _ : Field (ℤ ⧸ pZ) := Ideal.Quotient.field pZ
  have hp_in_P : ((p : ℤ) : 𝓞 L) ∈ P := by
    have hmem : (p : ℤ) ∈ pZ := Ideal.subset_span rfl
    rw [← hP_over] at hmem
    exact hmem
  have hchar_of_p : ∀ {R : Type} [CommRing R] [Nontrivial R], ((p : ℕ) : R) = 0 → CharP R p := by
    intro R _ _ hp0
    constructor
    intro n
    constructor
    · intro hn
      by_contra hndvd
      have hcop : Nat.Coprime p n := hp.coprime_iff_not_dvd.mpr hndvd
      have hab := Nat.gcd_eq_gcd_ab p n
      have h1 : (1 : R) = 0 := by
        have h := congrArg (Int.cast (R := R)) hab
        simp only [hcop.gcd_eq_one, Nat.cast_one, Int.cast_one, Int.cast_add, Int.cast_mul,
          Int.cast_natCast, hp0, hn, zero_mul, add_zero] at h
        exact h
      exact one_ne_zero h1
    · rintro ⟨k, rfl⟩; rw [Nat.cast_mul, hp0, zero_mul]
  have hchar_kP : CharP (𝓞 L ⧸ P) p := hchar_of_p (R := 𝓞 L ⧸ P) (by
    rw [← map_natCast (Ideal.Quotient.mk P), Ideal.Quotient.eq_zero_iff_mem]
    exact_mod_cast hp_in_P)
  have hchar_kp : CharP (ℤ ⧸ pZ) p := hchar_of_p (R := ℤ ⧸ pZ) (by
    rw [← map_natCast (Ideal.Quotient.mk pZ), Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span rfl)
  have hkP_fin : Finite (𝓞 L ⧸ P) := by
    have hfin_Z : Module.Finite ℤ (𝓞 L ⧸ P) :=
      Module.Finite.of_surjective (Ideal.Quotient.mkₐ ℤ P).toLinearMap Ideal.Quotient.mk_surjective
    have hfin_mod : Module.Finite (ℤ ⧸ pZ) (𝓞 L ⧸ P) :=
      Module.Finite.of_restrictScalars_finite ℤ (ℤ ⧸ pZ) (𝓞 L ⧸ P)
    have hkp_fin : Finite (ℤ ⧸ pZ) := by
      let e : ℤ ⧸ pZ ≃+* ZMod p := Int.quotientSpanNatEquivZMod p
      exact Finite.of_equiv (ZMod p) e.toEquiv.symm
    exact Module.finite_of_finite (ℤ ⧸ pZ)
  let frobRing : (𝓞 L ⧸ P) ≃+* (𝓞 L ⧸ P) := frobeniusEquiv (𝓞 L ⧸ P) p
  let frobGal : (𝓞 L ⧸ P) ≃ₐ[ℤ ⧸ pZ] (𝓞 L ⧸ P) :=
    { frobRing with
      commutes' := fun r ↦ by
        obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective r
        change (algebraMap (ℤ ⧸ pZ) (𝓞 L ⧸ P) (Ideal.Quotient.mk pZ z)) ^ p = _
        have hz : algebraMap (ℤ ⧸ pZ) (𝓞 L ⧸ P) (Ideal.Quotient.mk pZ z) = (z : 𝓞 L ⧸ P) := by
          have hm : Ideal.Quotient.mk pZ z = (z : ℤ ⧸ pZ) := by
            simpa only [Int.cast_id] using map_intCast (Ideal.Quotient.mk pZ) z
          rw [hm, map_intCast]
        rw [hz]
        have hzm : (z : 𝓞 L ⧸ P) = (ZMod.castHom (dvd_refl p) (𝓞 L ⧸ P)) (z : ZMod p) := by
          simp
        rw [hzm, ← map_pow, ZMod.pow_card] }
  let _ : MulSemiringAction (L ≃ₐ[ℚ] L) (𝓞 L) := IsIntegralClosure.MulSemiringAction ℤ ℚ L (𝓞 L)
  have _ : IsGaloisGroup (L ≃ₐ[ℚ] L) ℤ (𝓞 L) :=
    IsGaloisGroup.of_isFractionRing (L ≃ₐ[ℚ] L) ℤ (𝓞 L) ℚ L
  obtain ⟨⟨σL, hσL_stab⟩, hσL_frob⟩ :=
    Ideal.Quotient.stabilizerHom_surjective (G := L ≃ₐ[ℚ] L) pZ P frobGal
  let σ : Field.absoluteGaloisGroup ℚ := σL.liftNormal (AlgebraicClosure ℚ)
  have hsmul_eq : ∀ x : 𝓞 L, σL • x = ⟨σL x.1, x.2.map σL.toAlgHom⟩ := fun x ↦ by
    apply Subtype.ext
    exact algebraMap_galRestrict_apply ℤ σL x
  have hfrob_mk : ∀ x : 𝓞 L,
      Ideal.Quotient.mk P ⟨σL x.1, x.2.map σL.toAlgHom⟩ = (Ideal.Quotient.mk P x) ^ p := by
    intro x
    have h1 := AlgEquiv.congr_fun hσL_frob (Ideal.Quotient.mk P x)
    rw [← hsmul_eq x]
    exact h1
  refine ⟨L, hL_fd, hL_gal, P, hP_max, hP_lies, σL, σ, hS_sub, ?_, ?_, ?_, hfrob_mk⟩
  · intro x
    exact AlgEquiv.liftNormal_commutes σL (AlgebraicClosure ℚ) x
  · intro x
    exact x.2.map σL.toAlgHom
  · intro x
    let y : 𝓞 L := ⟨σL x.1, x.2.map σL.toAlgHom⟩
    change x ∈ P ↔ y ∈ P
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← Ideal.Quotient.eq_zero_iff_mem]
    have hy : Ideal.Quotient.mk P y = (Ideal.Quotient.mk P x) ^ p := hfrob_mk x
    rw [hy]
    exact ⟨fun h ↦ by rw [h, zero_pow hp.ne_zero], fun h ↦ eq_zero_of_pow_eq_zero h⟩

end SplittingFieldAndFrob

end Mod5Sec23

-- ============================================================================
-- Section 3: Abstract DVR reduction and formal-group 5-torsion injectivity
-- ============================================================================

namespace Mod5Sec3

open WeierstrassCurve IsDedekindDomain NumberField Polynomial
open scoped Classical

section AbstractDVRReduction

/-- Minimal interface for a discrete valuation on a field `L` with residue field `k`. -/
structure DVRVal (L k : Type*) [Field L] [Field k] where
  ord : L → ℤ
  ord_zero : ord 0 = 0
  ord_one : ord 1 = 0
  ord_neg : ∀ x, ord (-x) = ord x
  ord_mul : ∀ {x y}, x ≠ 0 → y ≠ 0 → ord (x * y) = ord x + ord y
  ord_add_ge : ∀ {x y}, x ≠ 0 → y ≠ 0 → x + y ≠ 0 → min (ord x) (ord y) ≤ ord (x + y)
  res : L → k
  res_zero : res 0 = 0
  res_one : res 1 = 1
  res_add : ∀ {x y}, (x = 0 ∨ 0 ≤ ord x) → (y = 0 ∨ 0 ≤ ord y) → res (x + y) = res x + res y
  res_neg : ∀ {x}, (x = 0 ∨ 0 ≤ ord x) → res (-x) = -res x
  res_mul : ∀ {x y}, (x = 0 ∨ 0 ≤ ord x) → (y = 0 ∨ 0 ≤ ord y) → res (x * y) = res x * res y
  res_eq_zero_iff : ∀ {x}, (x = 0 ∨ 0 ≤ ord x) → (res x = 0 ↔ x = 0 ∨ 0 < ord x)

namespace DVRVal

variable {L k : Type*} [Field L] [Field k] (v : DVRVal L k)

def leO (n : ℤ) (x : L) : Prop := x = 0 ∨ n ≤ v.ord x

lemma leO_zero (n : ℤ) : v.leO n 0 := Or.inl rfl

lemma leO_of_le {m n : ℤ} {x : L} (hmn : m ≤ n) (hx : v.leO n x) : v.leO m x :=
  hx.elim Or.inl (fun h ↦ Or.inr (hmn.trans h))

lemma ord_inv {x : L} (hx : x ≠ 0) : v.ord x⁻¹ = -v.ord x := by
  have h := v.ord_mul hx (inv_ne_zero hx)
  rw [mul_inv_cancel₀ hx, v.ord_one] at h; omega

lemma ord_div {x y : L} (hx : x ≠ 0) (hy : y ≠ 0) : v.ord (x / y) = v.ord x - v.ord y := by
  rw [div_eq_mul_inv, v.ord_mul hx (inv_ne_zero hy), v.ord_inv hy]; omega

lemma ord_pow {x : L} (hx : x ≠ 0) (n : ℕ) : v.ord (x ^ n) = n * v.ord x := by
  induction n with
  | zero => simp [v.ord_one]
  | succ n ih => rw [pow_succ, v.ord_mul (pow_ne_zero n hx) hx, ih]; push_cast; ring

lemma leO_neg {n : ℤ} {x : L} (hx : v.leO n x) : v.leO n (-x) := by
  rcases hx with rfl | h
  · left; simp
  · right; rwa [v.ord_neg]

lemma leO_add {n : ℤ} {x y : L} (hx : v.leO n x) (hy : v.leO n y) : v.leO n (x + y) := by
  by_cases hxy : x + y = 0
  · exact Or.inl hxy
  · rcases hx with rfl | hx'
    · rw [zero_add] at hxy ⊢; exact hy
    · rcases hy with rfl | hy'
      · rw [add_zero] at hxy ⊢; exact Or.inr hx'
      · by_cases hx0 : x = 0
        · rw [hx0, zero_add]; exact Or.inr hy'
        · by_cases hy0 : y = 0
          · rw [hy0, add_zero]; exact Or.inr hx'
          · right; exact (le_min hx' hy').trans (v.ord_add_ge hx0 hy0 hxy)

lemma leO_sub {n : ℤ} {x y : L} (hx : v.leO n x) (hy : v.leO n y) : v.leO n (x - y) := by
  rw [sub_eq_add_neg]; exact v.leO_add hx (v.leO_neg hy)

lemma leO_mul {m n : ℤ} {x y : L} (hx : v.leO m x) (hy : v.leO n y) : v.leO (m + n) (x * y) := by
  rcases hx with rfl | hx'
  · left; simp
  · rcases hy with rfl | hy'
    · left; simp
    · by_cases hx0 : x = 0
      · left; simp [hx0]
      · by_cases hy0 : y = 0
        · left; simp [hy0]
        · right; rw [v.ord_mul hx0 hy0]; omega

lemma leO_pow {n : ℤ} {x : L} (hx : v.leO n x) (m : ℕ) : v.leO (m * n) (x ^ m) := by
  induction m with
  | zero => simp [leO, v.ord_one]
  | succ m ih =>
      rw [pow_succ]
      have h := v.leO_mul ih hx
      convert h using 1; push_cast; ring

lemma leO_natCast (n : ℕ) : v.leO 0 (n : L) := by
  induction n with
  | zero => simp [leO]
  | succ n ih => rw [Nat.cast_succ]; exact v.leO_add ih (Or.inr (by rw [v.ord_one]))

lemma ord_add_eq_left {x y : L} (hx : x ≠ 0) (hy : v.leO (v.ord x + 1) y) :
    x + y ≠ 0 ∧ v.ord (x + y) = v.ord x := by
  rcases hy with rfl | hy'
  · exact ⟨by simpa using hx, by simp⟩
  · by_cases hy0 : y = 0
    · rw [hy0, add_zero]; exact ⟨hx, rfl⟩
    · have hne : x + y ≠ 0 := by
        intro h0
        have heq : y = -x := eq_neg_of_add_eq_zero_right h0
        rw [heq, v.ord_neg] at hy'; omega
      refine ⟨hne, le_antisymm ?_ ?_⟩
      · have h1 := v.ord_add_ge hne (neg_ne_zero.mpr hy0) (by simpa using hx)
        rw [add_neg_cancel_right, v.ord_neg] at h1
        omega
      · have h1 := v.ord_add_ge hx hy0 hne
        omega

lemma ord_sub_eq_left {x y : L} (hx : x ≠ 0) (hy : v.leO (v.ord x + 1) y) :
    x - y ≠ 0 ∧ v.ord (x - y) = v.ord x := by
  rw [sub_eq_add_neg]; exact v.ord_add_eq_left hx (v.leO_neg hy)

lemma res_sub {x y : L} (hx : v.leO 0 x) (hy : v.leO 0 y) :
    v.res (x - y) = v.res x - v.res y := by
  rw [sub_eq_add_neg, v.res_add hx (v.leO_neg hy), v.res_neg hy, sub_eq_add_neg]

lemma res_pow {x : L} (hx : v.leO 0 x) (n : ℕ) : v.res (x ^ n) = (v.res x) ^ n := by
  induction n with
  | zero => simp [v.res_one]
  | succ n ih =>
      have hpow : v.leO 0 (x ^ n) := by
        have := v.leO_pow hx n; rwa [mul_zero] at this
      rw [pow_succ, pow_succ, v.res_mul hpow hx, ih]

lemma res_natCast (n : ℕ) : v.res (n : L) = (n : k) := by
  induction n with
  | zero => simp [v.res_zero]
  | succ n ih =>
      rw [Nat.cast_succ, Nat.cast_succ, v.res_add (v.leO_natCast n) (Or.inr (by rw [v.ord_one])),
        ih, v.res_one]

lemma ord_eq_zero_of_res_ne_zero {x : L} (hx : v.leO 0 x) (hres : v.res x ≠ 0) :
    x ≠ 0 ∧ v.ord x = 0 := by
  have hnot := (v.res_eq_zero_iff hx).not.mp hres
  have hne : x ≠ 0 := fun h0 ↦ hnot (Or.inl h0)
  have hge : 0 ≤ v.ord x := hx.resolve_left hne
  have hle : v.ord x ≤ 0 := by by_contra hgt; exact hnot (Or.inr (by omega))
  exact ⟨hne, le_antisymm hle hge⟩

lemma res_div {x y : L} (hx : v.leO 0 x) (hy : y ≠ 0) (hy0 : v.ord y = 0) :
    v.res (x / y) = v.res x / v.res y := by
  have hy_le : v.leO 0 y := Or.inr (le_of_eq hy0.symm)
  have hres_y : v.res y ≠ 0 := by
    intro h0; rcases (v.res_eq_zero_iff hy_le).mp h0 with rfl | hpos
    · exact hy rfl
    · omega
  have hxy_le : v.leO 0 (x / y) := by
    by_cases hx0 : x = 0
    · left; simp [hx0]
    · right; rw [v.ord_div hx0 hy, hy0, sub_zero]
      exact hx.resolve_left hx0
  rw [eq_div_iff hres_y, ← v.res_mul hxy_le hy_le, div_mul_cancel₀ _ hy]

lemma res_eq_of_sub_leO1 {x y : L} (hx : v.leO 0 x) (hy : v.leO 0 y) (hxy : v.leO 1 (x - y)) :
    v.res x = v.res y := by
  rw [← sub_eq_zero, ← v.res_sub hx hy]
  exact (v.res_eq_zero_iff (v.leO_sub hx hy)).mpr (hxy.imp id fun h ↦ by omega)

end DVRVal

/-- Pure algebraic Vieta identity for the formal group line `s = α t + β` intersecting
    `s = t^3 + A t s^2 + B s^3`. Kept with opaque parameters so `ring`/`linear_combination`
    executes instantaneously. -/
lemma vieta_formal_group_alg {L : Type*} [Field L]
    (A B t₁ s₁ t₂ s₂ α β t3' s3' : L)
    (hs₁_ne : s₁ ≠ 0) (hs₂_ne : s₂ ≠ 0) (hβ_ne : β ≠ 0)
    (hC3_ne : 1 + A * α ^ 2 + B * α ^ 3 ≠ 0)
    (hts₁ : s₁ = t₁ ^ 3 + A * t₁ * s₁ ^ 2 + B * s₁ ^ 3)
    (hts₂ : s₂ = t₂ ^ 3 + A * t₂ * s₂ ^ 2 + B * s₂ ^ 3)
    (hβ1 : s₁ = α * t₁ + β) (hβ2 : s₂ = α * t₂ + β) (hβ3 : s3' = α * t3' + β)
    (hD_α : α * (1 - A * t₁ * (s₁ + s₂) - B * (s₁ ^ 2 + s₁ * s₂ + s₂ ^ 2)) =
      t₂ ^ 2 + t₁ * t₂ + t₁ ^ 2 + A * s₂ ^ 2)
    (ht3'_def : (1 + A * α ^ 2 + B * α ^ 3) * (t₁ + t₂ + t3') =
      -(2 * A * α * β + 3 * B * α ^ 2 * β)) :
    s3' ≠ 0 ∧
    (s3' = t3' ^ 3 + A * t3' * s3' ^ 2 + B * s3' ^ 3) ∧
    (t₁ / s₁ + t₂ / s₂ + t3' / s3' = (α / β) ^ 2) := by
  set C3 : L := 1 + A * α ^ 2 + B * α ^ 3
  set C2 : L := 2 * A * α * β + 3 * B * α ^ 2 * β
  set C1 : L := A * β ^ 2 + 3 * B * α * β ^ 2 - α
  set C0 : L := B * β ^ 3 - β
  have hQ_eval : ∀ t : L, C3 * t ^ 3 + C2 * t ^ 2 + C1 * t + C0 =
      t ^ 3 + A * t * (α * t + β) ^ 2 + B * (α * t + β) ^ 3 - (α * t + β) := fun t ↦ by
    unfold C3 C2 C1 C0; ring
  have hQt1 : C3 * t₁ ^ 3 + C2 * t₁ ^ 2 + C1 * t₁ + C0 = 0 := by
    rw [hQ_eval, ← hβ1]; linear_combination -hts₁
  have hQt2 : C3 * t₂ ^ 3 + C2 * t₂ ^ 2 + C1 * t₂ + C0 = 0 := by
    rw [hQ_eval, ← hβ2]; linear_combination -hts₂
  have hVieta1 : C3 * (t₁ + t₂ + t3') = -C2 := ht3'_def
  have hVieta2 : C3 * (t₁ * t₂ + t₁ * t3' + t₂ * t3') = C1 := by
    have hquad_t2 : C3 * t₂ ^ 2 + (C3 * t₁ + C2) * t₂ + (C3 * t₁ ^ 2 + C2 * t₁ + C1) = 0 := by
      by_cases ht12 : t₂ = t₁
      · subst ht12
        have hs12 : s₂ = s₁ := by rw [hβ2, hβ1]
        rw [hs12] at hD_α
        unfold C3 C2 C1
        have hβ1' : β = s₁ - α * t₂ := by linear_combination -hβ1
        rw [hβ1']
        linear_combination -hD_α
      · have hfac : (t₂ - t₁) * (C3 * t₂ ^ 2 + (C3 * t₁ + C2) * t₂ + (C3 * t₁ ^ 2 + C2 * t₁ + C1)) = 0 := by
          linear_combination hQt2 - hQt1
        exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr ht12)
    linear_combination (t₁ + t₂) * hVieta1 - hquad_t2
  have hVieta3 : C3 * (t₁ * t₂ * t3') = -C0 := by
    linear_combination hQt1 + t₁ * hVieta2 - t₁ ^ 2 * hVieta1
  have hQt3 : s3' = t3' ^ 3 + A * t3' * s3' ^ 2 + B * s3' ^ 3 := by
    have h1 : C3 * t3' ^ 3 + C2 * t3' ^ 2 + C1 * t3' + C0 = 0 := by
      linear_combination t3' ^ 2 * hVieta1 - t3' * hVieta2 + hVieta3
    rw [hQ_eval, ← hβ3] at h1
    linear_combination -h1
  have hprod_s : C3 * (s₁ * s₂ * s3') = β ^ 3 := by
    rw [hβ1, hβ2, hβ3]
    dsimp only [C3, C2, C1, C0] at hVieta1 hVieta2 hVieta3 ⊢
    linear_combination α ^ 3 * hVieta3 + α ^ 2 * β * hVieta2 + α * β ^ 2 * hVieta1
  have hsum_ts : C3 * (t₁ * s₂ * s3' + s₁ * t₂ * s3' + s₁ * s₂ * t3') = α ^ 2 * β := by
    rw [hβ1, hβ2, hβ3]
    dsimp only [C3, C2, C1, C0] at hVieta1 hVieta2 hVieta3 ⊢
    linear_combination 3 * α ^ 2 * hVieta3 + 2 * α * β * hVieta2 + β ^ 2 * hVieta1
  have hs3'_ne : s3' ≠ 0 := by
    intro h0; rw [h0, mul_zero, mul_zero] at hprod_s
    exact pow_ne_zero 3 hβ_ne hprod_s.symm
  refine ⟨hs3'_ne, hQt3, ?_⟩
  have hden : s₁ * s₂ * s3' ≠ 0 := mul_ne_zero (mul_ne_zero hs₁_ne hs₂_ne) hs3'_ne
  have h1 : t₁ / s₁ + t₂ / s₂ + t3' / s3' =
      (t₁ * s₂ * s3' + s₁ * t₂ * s3' + s₁ * s₂ * t3') / (s₁ * s₂ * s3') := by
    field_simp [hs₁_ne, hs₂_ne, hs3'_ne]
  rw [h1, div_pow, div_eq_div_iff hden (pow_ne_zero 2 hβ_ne)]
  apply mul_left_cancel₀ hC3_ne
  calc C3 * ((t₁ * s₂ * s3' + s₁ * t₂ * s3' + s₁ * s₂ * t3') * β ^ 2)
      = (C3 * (t₁ * s₂ * s3' + s₁ * t₂ * s3' + s₁ * s₂ * t3')) * β ^ 2 := by ring
    _ = (α ^ 2 * β) * β ^ 2 := by rw [hsum_ts]
    _ = α ^ 2 * β ^ 3 := by ring
    _ = α ^ 2 * (C3 * (s₁ * s₂ * s3')) := by rw [hprod_s]
    _ = C3 * (α ^ 2 * (s₁ * s₂ * s3')) := by ring

section ShortWeierstrassDVR

variable {L k : Type*} [Field L] [Field k] (v : DVRVal L k)
variable (E : WeierstrassCurve.Affine L)

/-- The reduced short Weierstrass curve over `k`. -/
def redCurve : WeierstrassCurve.Affine k where
  a₁ := 0
  a₂ := 0
  a₃ := 0
  a₄ := v.res E.a₄
  a₆ := v.res E.a₆

lemma short_eq_iff (ha₁ : E.a₁ = 0) (ha₂ : E.a₂ = 0) (ha₃ : E.a₃ = 0) (x y : L) :
    E.Equation x y ↔ y ^ 2 = x ^ 3 + E.a₄ * x + E.a₆ := by
  rw [Affine.equation_iff]; simp [ha₁, ha₂, ha₃]

lemma short_negY (ha₁ : E.a₁ = 0) (ha₃ : E.a₃ = 0) (x y : L) : E.negY x y = -y := by
  unfold Affine.negY; simp [ha₁, ha₃]

lemma redCurve_eq_iff (x y : k) :
    (redCurve v E).Equation x y ↔ y ^ 2 = x ^ 3 + v.res E.a₄ * x + v.res E.a₆ := by
  rw [Affine.equation_iff]; simp [redCurve]

lemma redCurve_negY (x y : k) : (redCurve v E).negY x y = -y := by
  unfold Affine.negY; simp [redCurve]

lemma point_ord_dichotomy (hA_int : v.leO 0 E.a₄) (hB_int : v.leO 0 E.a₆)
    {x y : L} (hEq : y ^ 2 = x ^ 3 + E.a₄ * x + E.a₆) :
    (v.leO 0 x ∧ v.leO 0 y) ∨
    (x ≠ 0 ∧ y ≠ 0 ∧ ∃ r : ℤ, 1 ≤ r ∧ v.ord x = -2 * r ∧ v.ord y = -3 * r) := by
  by_cases hx : v.leO 0 x
  · left
    refine ⟨hx, ?_⟩
    by_cases hy0 : y = 0
    · exact Or.inl hy0
    · right
      have hx3 : v.leO 0 (x ^ 3) := by have := v.leO_pow hx 3; rwa [mul_zero] at this
      have hAx : v.leO 0 (E.a₄ * x) := by have := v.leO_mul hA_int hx; rwa [add_zero] at this
      have hrhs : v.leO 0 (x ^ 3 + E.a₄ * x + E.a₆) := v.leO_add (v.leO_add hx3 hAx) hB_int
      rw [← hEq] at hrhs
      have hsq := hrhs.resolve_left (pow_ne_zero 2 hy0)
      rw [v.ord_pow hy0 2] at hsq
      omega
  · right
    have hx0 : x ≠ 0 := fun h0 ↦ hx (Or.inl h0)
    have hox_neg : v.ord x < 0 := by
      by_contra hge; exact hx (Or.inr (by omega))
    have hlead : v.ord (x ^ 3) = 3 * v.ord x := v.ord_pow hx0 3
    have htail : v.leO (3 * v.ord x + 1) (E.a₄ * x + E.a₆) := by
      have h1 : v.leO (0 + v.ord x) (E.a₄ * x) := v.leO_mul hA_int (Or.inr le_rfl)
      exact v.leO_add (v.leO_of_le (by omega) h1) (v.leO_of_le (by omega) hB_int)
    have hrhs := v.ord_add_eq_left (pow_ne_zero 3 hx0) (by rw [hlead]; exact htail)
    have hy2_eq : y ^ 2 = x ^ 3 + (E.a₄ * x + E.a₆) := by linear_combination hEq
    have hy0 : y ≠ 0 := by
      intro hy0'; rw [hy0', zero_pow (by norm_num)] at hy2_eq
      exact hrhs.1 hy2_eq.symm
    have hoy2 : 2 * v.ord y = 3 * v.ord x := by
      have h1 := v.ord_pow hy0 2
      rw [hy2_eq, hrhs.2, hlead] at h1
      omega
    refine ⟨hx0, hy0, v.ord x - v.ord y, ?_, ?_, ?_⟩ <;> omega

lemma ord_nat_eq_zero {n : ℕ} (hnk : (n : k) ≠ 0) : (n : L) ≠ 0 ∧ v.ord (n : L) = 0 :=
  v.ord_eq_zero_of_res_ne_zero (v.leO_natCast n) (by rw [v.res_natCast]; exact hnk)

/-- Pointwise reduction map `E(L) → E_red(k)`. -/
noncomputable def redPtFun (ha₁ : E.a₁ = 0) (ha₂ : E.a₂ = 0) (ha₃ : E.a₃ = 0)
    (hA_int : v.leO 0 E.a₄) (hB_int : v.leO 0 E.a₆)
    (hEll_red : (redCurve v E).IsElliptic) :
    E.Point → (redCurve v E).Point
  | .zero => 0
  | .some x y h =>
    if hx : v.leO 0 x ∧ v.leO 0 y then
      Affine.Point.some (v.res x) (v.res y) (by
        have hEq : (redCurve v E).Equation (v.res x) (v.res y) := by
          rw [redCurve_eq_iff]
          have h1 := (short_eq_iff E ha₁ ha₂ ha₃ x y).mp h.1
          have hx3 : v.leO 0 (x ^ 3) := by have := v.leO_pow hx.1 3; rwa [mul_zero] at this
          have hAx : v.leO 0 (E.a₄ * x) := by have := v.leO_mul hA_int hx.1; rwa [add_zero] at this
          have hres := congrArg v.res h1
          rw [v.res_pow hx.2 2, v.res_add (v.leO_add hx3 hAx) hB_int, v.res_add hx3 hAx,
            v.res_pow hx.1 3, v.res_mul hA_int hx.1] at hres
          exact hres
        exact (Affine.equation_iff_nonsingular_of_Δ_ne_zero
          (WeierstrassCurve.isUnit_Δ (W := redCurve v E)).ne_zero).mp hEq)
    else 0

/-- Case 4 (both points in kernel `E₁`): sum stays in `E₁` and `t(P₁ + P₂) ≡ t(P₁) + t(P₂) (mod π^{5r})`. -/
lemma kernel_add_mem_and_t_congr
    (ha₁ : E.a₁ = 0) (ha₂ : E.a₂ = 0) (ha₃ : E.a₃ = 0)
    (hA_int : v.leO 0 E.a₄) (hB_int : v.leO 0 E.a₆)
    (h2L : (2 : L) ≠ 0)
    {x₁ y₁ x₂ y₂ : L}
    (hEq₁ : y₁ ^ 2 = x₁ ^ 3 + E.a₄ * x₁ + E.a₆)
    (hEq₂ : y₂ ^ 2 = x₂ ^ 3 + E.a₄ * x₂ + E.a₆)
    {r₁ r₂ : ℤ} (hr₁ : 1 ≤ r₁) (hr₂ : 1 ≤ r₂)
    (hx₁_ne : x₁ ≠ 0) (hy₁_ne : y₁ ≠ 0) (hx₂_ne : x₂ ≠ 0) (hy₂_ne : y₂ ≠ 0)
    (hox₁ : v.ord x₁ = -2 * r₁) (hoy₁ : v.ord y₁ = -3 * r₁)
    (hox₂ : v.ord x₂ = -2 * r₂) (hoy₂ : v.ord y₂ = -3 * r₂)
    (hnot_neg : ¬(x₁ = x₂ ∧ y₁ = -y₂)) :
    let lam := E.slope x₁ x₂ y₁ y₂
    let x₃ := E.addX x₁ x₂ lam
    let y₃ := E.addY x₁ x₂ y₁ lam
    x₃ ≠ 0 ∧ y₃ ≠ 0 ∧ v.ord x₃ < 0 ∧
    v.leO (5 * min r₁ r₂) ((-x₃ / y₃) - ((-x₁ / y₁) + (-x₂ / y₂))) := by
  intro lam x₃ y₃
  set r : ℤ := min r₁ r₂
  have hr : 1 ≤ r := le_min hr₁ hr₂
  set A : L := E.a₄
  set B : L := E.a₆
  set t₁ : L := -x₁ / y₁
  set s₁ : L := -1 / y₁
  set t₂ : L := -x₂ / y₂
  set s₂ : L := -1 / y₂
  have ht₁_ne : t₁ ≠ 0 := div_ne_zero (neg_ne_zero.mpr hx₁_ne) hy₁_ne
  have hs₁_ne : s₁ ≠ 0 := div_ne_zero (by norm_num) hy₁_ne
  have ht₂_ne : t₂ ≠ 0 := div_ne_zero (neg_ne_zero.mpr hx₂_ne) hy₂_ne
  have hs₂_ne : s₂ ≠ 0 := div_ne_zero (by norm_num) hy₂_ne
  have hot₁ : v.ord t₁ = r₁ := by
    unfold t₁; rw [v.ord_div (neg_ne_zero.mpr hx₁_ne) hy₁_ne, v.ord_neg, hox₁, hoy₁]; omega
  have hos₁ : v.ord s₁ = 3 * r₁ := by
    unfold s₁; rw [v.ord_div (by norm_num) hy₁_ne, v.ord_neg, v.ord_one, hoy₁]; omega
  have hot₂ : v.ord t₂ = r₂ := by
    unfold t₂; rw [v.ord_div (neg_ne_zero.mpr hx₂_ne) hy₂_ne, v.ord_neg, hox₂, hoy₂]; omega
  have hos₂ : v.ord s₂ = 3 * r₂ := by
    unfold s₂; rw [v.ord_div (by norm_num) hy₂_ne, v.ord_neg, v.ord_one, hoy₂]; omega
  have hlt₁ : v.leO r t₁ := Or.inr (by rw [hot₁]; exact min_le_left _ _)
  have hls₁ : v.leO (3 * r) s₁ := Or.inr (by rw [hos₁]; have := min_le_left r₁ r₂; omega)
  have hlt₂ : v.leO r t₂ := Or.inr (by rw [hot₂]; exact min_le_right _ _)
  have hls₂ : v.leO (3 * r) s₂ := Or.inr (by rw [hos₂]; have := min_le_right r₁ r₂; omega)
  have hts₁ : s₁ = t₁ ^ 3 + A * t₁ * s₁ ^ 2 + B * s₁ ^ 3 := by
    unfold t₁ s₁; field_simp [hy₁_ne]; linear_combination -hEq₁
  have hts₂ : s₂ = t₂ ^ 3 + A * t₂ * s₂ ^ 2 + B * s₂ ^ 3 := by
    unfold t₂ s₂; field_simp [hy₂_ne]; linear_combination -hEq₂
  have hx₁_ts : x₁ = t₁ / s₁ := by unfold t₁ s₁; field_simp [hy₁_ne]
  have hy₁_ts : y₁ = -1 / s₁ := by unfold s₁; field_simp [hy₁_ne]
  have hx₂_ts : x₂ = t₂ / s₂ := by unfold t₂ s₂; field_simp [hy₂_ne]
  have hy₂_ts : y₂ = -1 / s₂ := by unfold s₂; field_simp [hy₂_ne]
  set D : L := 1 - A * t₁ * (s₁ + s₂) - B * (s₁ ^ 2 + s₁ * s₂ + s₂ ^ 2)
  set N : L := t₂ ^ 2 + t₁ * t₂ + t₁ ^ 2 + A * s₂ ^ 2
  have hD_tail : v.leO (4 * r) (-(A * t₁ * (s₁ + s₂) + B * (s₁ ^ 2 + s₁ * s₂ + s₂ ^ 2))) := by
    apply v.leO_neg
    refine v.leO_add ?_ ?_
    · exact v.leO_of_le (by omega) (v.leO_mul (v.leO_mul hA_int hlt₁) (v.leO_add hls₁ hls₂))
    · have hsq1 : v.leO (6 * r) (s₁ ^ 2) := v.leO_of_le (by omega) (v.leO_pow hls₁ 2)
      have hsq2 : v.leO (6 * r) (s₁ * s₂) := v.leO_of_le (by omega) (v.leO_mul hls₁ hls₂)
      have hsq3 : v.leO (6 * r) (s₂ ^ 2) := v.leO_of_le (by omega) (v.leO_pow hls₂ 2)
      exact v.leO_of_le (by omega) (v.leO_mul hB_int (v.leO_add (v.leO_add hsq1 hsq2) hsq3))
  have hD_ord : D ≠ 0 ∧ v.ord D = 0 := by
    have hD_eq : D = 1 + (-(A * t₁ * (s₁ + s₂) + B * (s₁ ^ 2 + s₁ * s₂ + s₂ ^ 2))) := by ring
    rw [hD_eq]
    have h := v.ord_add_eq_left one_ne_zero (v.leO_of_le (by rw [v.ord_one]; omega) hD_tail)
    rwa [v.ord_one] at h
  set α : L := N / D
  set β : L := s₁ - α * t₁
  have hN_le : v.leO (2 * r) N := by
    unfold N
    refine v.leO_add (v.leO_add (v.leO_add ?_ ?_) ?_) ?_
    · exact v.leO_of_le (by omega) (v.leO_pow hlt₂ 2)
    · exact v.leO_of_le (by omega) (v.leO_mul hlt₁ hlt₂)
    · exact v.leO_of_le (by omega) (v.leO_pow hlt₁ 2)
    · exact v.leO_of_le (by omega) (v.leO_mul hA_int (v.leO_pow hls₂ 2))
  have hα_le : v.leO (2 * r) α := by
    unfold α
    by_cases hN0 : N = 0
    · left; simp [hN0]
    · right; rw [v.ord_div hN0 hD_ord.1, hD_ord.2, sub_zero]
      exact hN_le.resolve_left hN0
  have hβ_le : v.leO (3 * r) β :=
    v.leO_sub hls₁ (v.leO_of_le (by omega) (v.leO_mul hα_le hlt₁))
  have hD_α : α * D = N := div_mul_cancel₀ N hD_ord.1
  have hs_diff : s₂ - s₁ = α * (t₂ - t₁) := by
    unfold α
    rw [div_mul_eq_mul_div, eq_div_iff hD_ord.1]
    have h1 : s₂ - s₁ = (t₂ ^ 3 - t₁ ^ 3) + A * (t₂ * s₂ ^ 2 - t₁ * s₁ ^ 2) + B * (s₂ ^ 3 - s₁ ^ 3) := by
      linear_combination hts₂ - hts₁
    unfold D N; linear_combination h1
  have hβ1 : s₁ = α * t₁ + β := by unfold β; ring
  have hβ2 : s₂ = α * t₂ + β := by linear_combination hs_diff + hβ1
  have hβ_ne : β ≠ 0 := by
    intro hβ0
    have hs1_α : s₁ = α * t₁ := by linear_combination hβ1 + hβ0
    have hs2_α : s₂ = α * t₂ := by linear_combination hβ2 + hβ0
    have hx_eq : x₁ = x₂ := by
      rw [hx₁_ts, hx₂_ts, hs1_α, hs2_α]
      have hα_ne : α ≠ 0 := fun hα0 ↦ hs₁_ne (by rw [hs1_α, hα0, zero_mul])
      field_simp [ht₁_ne, ht₂_ne, hα_ne]
    have hy_eq : y₁ = y₂ := by
      have hfac : (y₁ - y₂) * (y₁ + y₂) = 0 := by
        rw [hx_eq] at hEq₁; linear_combination hEq₁ - hEq₂
      rcases mul_eq_zero.mp hfac with h0 | h0
      · exact sub_eq_zero.mp h0
      · exact absurd ⟨hx_eq, eq_neg_of_add_eq_zero_left h0⟩ hnot_neg
    have ht_eq : t₂ = t₁ := by unfold t₁ t₂; rw [hx_eq, hy_eq]
    have hs_eq : s₂ = s₁ := by unfold s₁ s₂; rw [hy_eq]
    have h3s : 3 * s₁ = s₁ := by
      have h1 : N * t₁ = s₁ * D := by rw [← hD_α]; linear_combination -D * hs1_α
      unfold N D at h1; rw [ht_eq, hs_eq] at h1
      linear_combination h1 + 3 * hts₁
    exact mul_ne_zero h2L hs₁_ne (by linear_combination h3s)
  have hlam_eq : lam = α / β := by
    unfold lam Affine.slope
    by_cases hx : x₁ = x₂
    · have hy_ne_neg : y₁ ≠ E.negY x₂ y₂ := fun h ↦ by
        rw [short_negY E ha₁ ha₃] at h; exact hnot_neg ⟨hx, h⟩
      rw [if_pos hx, if_neg hy_ne_neg]
      have hy_eq : y₁ = y₂ := by
        have hfac : (y₁ - y₂) * (y₁ + y₂) = 0 := by
          rw [hx] at hEq₁; linear_combination hEq₁ - hEq₂
        rcases mul_eq_zero.mp hfac with h0 | h0
        · exact sub_eq_zero.mp h0
        · exact absurd ⟨hx, eq_neg_of_add_eq_zero_left h0⟩ hnot_neg
      have ht_eq : t₂ = t₁ := by unfold t₁ t₂; rw [hx, hy_eq]
      have hs_eq : s₂ = s₁ := by unfold s₁ s₂; rw [hy_eq]
      rw [short_negY E ha₁ ha₃]; simp only [ha₁, ha₂]
      have h2y1 : y₁ - -y₁ ≠ 0 := by
        have : y₁ - -y₁ = 2 * y₁ := by ring
        rw [this]; exact mul_ne_zero h2L hy₁_ne
      rw [div_eq_div_iff h2y1 hβ_ne]
      have hnum_simp : 3 * x₁ ^ 2 + 2 * 0 * x₁ + E.a₄ - 0 * y₁ = 3 * x₁ ^ 2 + A := by ring
      rw [hnum_simp, hx₁_ts, hy₁_ts]
      have hD_α' : α * (1 - 2 * A * t₁ * s₁ - 3 * B * s₁ ^ 2) = 3 * t₁ ^ 2 + A * s₁ ^ 2 := by
        unfold D N at hD_α; rw [ht_eq, hs_eq] at hD_α; linear_combination hD_α
      have hmul_s : s₁ ^ 2 * ((3 * (t₁ / s₁) ^ 2 + A) * β) =
          s₁ ^ 2 * (α * (-1 / s₁ - -(-1 / s₁))) := by
        have hlhs : s₁ ^ 2 * ((3 * (t₁ / s₁) ^ 2 + A) * β) = (3 * t₁ ^ 2 + A * s₁ ^ 2) * β := by
          field_simp [hs₁_ne]
        have hrhs : s₁ ^ 2 * (α * (-1 / s₁ - -(-1 / s₁))) = -2 * α * s₁ := by
          field_simp [hs₁_ne]; ring
        rw [hlhs, hrhs]
        have hβ1' : β = s₁ - α * t₁ := by linear_combination -hβ1
        rw [hβ1']
        linear_combination -s₁ * hD_α' + 3 * α * hts₁
      exact mul_left_cancel₀ (pow_ne_zero 2 hs₁_ne) hmul_s
    · rw [if_neg hx]
      have hdx : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
      rw [div_eq_div_iff hdx hβ_ne, hx₁_ts, hy₁_ts, hx₂_ts, hy₂_ts]
      have hmul_s : s₁ * s₂ * ((-1 / s₁ - -1 / s₂) * β) =
          s₁ * s₂ * (α * (t₁ / s₁ - t₂ / s₂)) := by
        have h1 : s₁ * s₂ * ((-1 / s₁ - -1 / s₂) * β) = (s₁ - s₂) * β := by
          field_simp [hs₁_ne, hs₂_ne]; ring
        have h2 : s₁ * s₂ * (α * (t₁ / s₁ - t₂ / s₂)) = α * (t₁ * s₂ - t₂ * s₁) := by
          field_simp [hs₁_ne, hs₂_ne]
        rw [h1, h2, hβ1, hβ2]; ring
      exact mul_left_cancel₀ (mul_ne_zero hs₁_ne hs₂_ne) hmul_s
  set C3 : L := 1 + A * α ^ 2 + B * α ^ 3
  set C2 : L := 2 * A * α * β + 3 * B * α ^ 2 * β
  have hC3_ord : C3 ≠ 0 ∧ v.ord C3 = 0 := by
    have htail : v.leO (4 * r) (A * α ^ 2 + B * α ^ 3) := by
      refine v.leO_add ?_ ?_
      · exact v.leO_of_le (by omega) (v.leO_mul hA_int (v.leO_pow hα_le 2))
      · exact v.leO_of_le (by omega) (v.leO_mul hB_int (v.leO_pow hα_le 3))
    have h := v.ord_add_eq_left one_ne_zero (v.leO_of_le (by rw [v.ord_one]; omega) htail)
    have hC3_eq : C3 = 1 + (A * α ^ 2 + B * α ^ 3) := by unfold C3; ring
    rw [hC3_eq]; rwa [v.ord_one] at h
  have hC2_le : v.leO (5 * r) C2 := by
    unfold C2
    refine v.leO_add ?_ ?_
    · exact v.leO_of_le (by omega) (v.leO_mul (v.leO_mul (v.leO_mul (v.leO_natCast 2) hA_int) hα_le) hβ_le)
    · exact v.leO_of_le (by omega) (v.leO_mul (v.leO_mul (v.leO_mul (v.leO_natCast 3) hB_int) (v.leO_pow hα_le 2)) hβ_le)
  set t3' : L := -(t₁ + t₂) - C2 / C3
  set s3' : L := α * t3' + β
  have ht3'_le : v.leO r t3' := by
    unfold t3'
    refine v.leO_sub (v.leO_neg (v.leO_add hlt₁ hlt₂)) ?_
    by_cases hC20 : C2 = 0
    · left; simp [hC20]
    · right; rw [v.ord_div hC20 hC3_ord.1, hC3_ord.2, sub_zero]
      have := hC2_le.resolve_left hC20; omega
  have hs3'_le : v.leO (3 * r) s3' :=
    v.leO_add (v.leO_of_le (by omega) (v.leO_mul hα_le ht3'_le)) hβ_le
  have ht3'_vieta : C3 * (t₁ + t₂ + t3') = -C2 := by
    have h1 : t₁ + t₂ + t3' = -(C2 / C3) := by
      have : t3' = -(t₁ + t₂) - C2 / C3 := rfl
      rw [this]; ring
    rw [h1, mul_neg, mul_div_cancel₀ _ hC3_ord.1]
  obtain ⟨hs3'_ne, hts3, hsum_x⟩ :=
    vieta_formal_group_alg A B t₁ s₁ t₂ s₂ α β t3' s3' hs₁_ne hs₂_ne hβ_ne hC3_ord.1
      hts₁ hts₂ hβ1 hβ2 rfl hD_α ht3'_vieta
  have hx₃_eq : x₃ = t3' / s3' := by
    have hx₃_f : x₃ = (α / β) ^ 2 - x₁ - x₂ := by
      unfold x₃ Affine.addX; rw [hlam_eq]; simp only [ha₁, ha₂]; ring
    rw [hx₁_ts, hx₂_ts, ← hsum_x] at hx₃_f
    linear_combination hx₃_f
  have hy₃_eq : y₃ = 1 / s3' := by
    have hy₃_f : y₃ = -(α / β) * (x₃ - x₁) - y₁ := by
      have h0 : y₃ = -lam * (x₃ - x₁) - y₁ := by
        unfold y₃ x₃ Affine.addY Affine.negAddY Affine.negY; simp only [ha₁, ha₃]; ring
      rwa [hlam_eq] at h0
    have hline1 : y₁ = (α / β) * x₁ - 1 / β := by
      rw [hx₁_ts, hy₁_ts]
      have h1 : (α / β) * (t₁ / s₁) - 1 / β = (α * t₁ - s₁) / (β * s₁) := by
        field_simp [hs₁_ne, hβ_ne]
      rw [h1, hβ1]
      have h2 : α * t₁ - (α * t₁ + β) = -β := by ring
      rw [h2]; field_simp [hs₁_ne, hβ_ne]
    rw [hy₃_f, hline1, hx₃_eq]
    have h1 : -(α / β) * (t3' / s3' - x₁) - ((α / β) * x₁ - 1 / β) = (s3' - α * t3') / (β * s3') := by
      field_simp [hβ_ne, hs3'_ne]; ring
    rw [h1]
    have h2 : s3' - α * t3' = β := by
      have : s3' = α * t3' + β := rfl
      rw [this, add_sub_cancel_left]
    rw [h2]; field_simp [hβ_ne, hs3'_ne]
  have hy₃_ne : y₃ ≠ 0 := by rw [hy₃_eq]; exact div_ne_zero one_ne_zero hs3'_ne
  have hoy₃_neg : v.ord y₃ ≤ -3 * r := by
    rw [hy₃_eq, v.ord_div one_ne_zero hs3'_ne, v.ord_one]
    have := hs3'_le.resolve_left hs3'_ne; omega
  have hx₃_ne : x₃ ≠ 0 := by
    intro hx0
    have ht30 : t3' = 0 := by
      rw [hx₃_eq] at hx0; exact (div_eq_zero_iff.mp hx0).resolve_right hs3'_ne
    rw [ht30] at hts3
    have h1 : B * s3' ^ 2 = 1 := by
      apply mul_left_cancel₀ hs3'_ne
      have haux : ∀ u : L, u * (B * u ^ 2) = 0 ^ 3 + A * 0 * u ^ 2 + B * u ^ 3 := fun u ↦ by ring
      rw [haux s3', ← hts3, mul_one]
    have hle6 : v.leO (6 * r) (B * s3' ^ 2) :=
      v.leO_of_le (by omega) (v.leO_mul hB_int (v.leO_pow hs3'_le 2))
    rw [h1] at hle6
    have := hle6.resolve_left one_ne_zero
    rw [v.ord_one] at this; omega
  have hox₃_neg : v.ord x₃ < 0 := by
    have hEq₃ : y₃ ^ 2 = x₃ ^ 3 + A * x₃ + B := by
      rw [hx₃_eq, hy₃_eq]
      have haux : ∀ t u : L, u ≠ 0 → u = t ^ 3 + A * t * u ^ 2 + B * u ^ 3 →
          (1 / u) ^ 2 = (t / u) ^ 3 + A * (t / u) + B := fun t u hu htu ↦ by
        field_simp [hu]; linear_combination htu
      exact haux t3' s3' hs3'_ne hts3
    rcases point_ord_dichotomy v E hA_int hB_int hEq₃ with ⟨_, hy_le⟩ | ⟨_, _, r₃, hr₃, hox₃, _⟩
    · have := hy_le.resolve_left hy₃_ne; omega
    · omega
  refine ⟨hx₃_ne, hy₃_ne, hox₃_neg, ?_⟩
  have ht3_eq : -x₃ / y₃ = -t3' := by
    rw [hx₃_eq, hy₃_eq]
    have haux : ∀ t u : L, u ≠ 0 → -(t / u) / (1 / u) = -t := fun t u hu ↦ by field_simp [hu]
    exact haux t3' s3' hs3'_ne
  rw [ht3_eq]
  have hdiff : -t3' - (t₁ + t₂) = C2 / C3 := by
    have h0 : t3' = -(t₁ + t₂) - C2 / C3 := rfl
    rw [h0, neg_sub, sub_neg_eq_add, add_sub_cancel_right]
  change v.leO (5 * r) (-t3' - (t₁ + t₂))
  rw [hdiff]
  by_cases hC20 : C2 = 0
  · left; simp [hC20]
  · right; rw [v.ord_div hC20 hC3_ord.1, hC3_ord.2, sub_zero]
    exact hC2_le.resolve_left hC20

/-- Case 3 (one integral point `P₁`, one kernel point `P₂`): `P₁ + P₂` is integral and reduces to `P₁`. -/
lemma integral_add_kernel_res
    (ha₁ : E.a₁ = 0) (ha₂ : E.a₂ = 0) (ha₃ : E.a₃ = 0)
    (hA_int : v.leO 0 E.a₄) (hB_int : v.leO 0 E.a₆)
    {x₁ y₁ x₂ y₂ : L}
    (hEq₁ : y₁ ^ 2 = x₁ ^ 3 + E.a₄ * x₁ + E.a₆)
    (hEq₂ : y₂ ^ 2 = x₂ ^ 3 + E.a₄ * x₂ + E.a₆)
    (hx₁ : v.leO 0 x₁) (hy₁ : v.leO 0 y₁)
    {r : ℤ} (hr : 1 ≤ r) (hx₂_ne : x₂ ≠ 0) (_hy₂_ne : y₂ ≠ 0)
    (hox₂ : v.ord x₂ = -2 * r) (hoy₂ : v.ord y₂ = -3 * r) :
    let lam := E.slope x₁ x₂ y₁ y₂
    let x₃ := E.addX x₁ x₂ lam
    let y₃ := E.addY x₁ x₂ y₁ lam
    x₁ ≠ x₂ ∧ v.leO 0 x₃ ∧ v.leO 0 y₃ ∧ v.res x₃ = v.res x₁ ∧ v.res y₃ = v.res y₁ := by
  intro lam x₃ y₃
  set A : L := E.a₄
  set B : L := E.a₆
  have hdx_ord : x₂ - x₁ ≠ 0 ∧ v.ord (x₂ - x₁) = -2 * r := by
    have h := v.ord_sub_eq_left hx₂_ne (v.leO_of_le (by omega) hx₁)
    rwa [hox₂] at h
  have hx12 : x₁ ≠ x₂ := fun h ↦ hdx_ord.1 (by rw [h, sub_self])
  have hlam : lam = (y₂ - y₁) / (x₂ - x₁) := by
    unfold lam Affine.slope; rw [if_neg hx12]
    have h1 : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx12
    rw [div_eq_div_iff h1 hdx_ord.1]; ring
  have hx₃_f : x₃ = lam ^ 2 - x₁ - x₂ := by
    unfold x₃ Affine.addX; simp only [ha₁, ha₂]; ring
  have hy₃_f : y₃ = -lam * (x₃ - x₁) - y₁ := by
    unfold y₃ Affine.addY Affine.negAddY Affine.negY; simp only [ha₁, ha₃]; ring
  have hnum_x : (x₂ - x₁) ^ 2 * (x₃ - x₁) =
      3 * x₁ ^ 2 * x₂ - 2 * y₁ * y₂ + A * x₂ + (A * x₁ + 2 * B - x₁ ^ 3) := by
    rw [hx₃_f, hlam, div_pow]
    have h1 : (x₂ - x₁) ^ 2 * ((y₂ - y₁) ^ 2 / (x₂ - x₁) ^ 2 - x₁ - x₂ - x₁) =
        (y₂ - y₁) ^ 2 - (2 * x₁ + x₂) * (x₂ - x₁) ^ 2 := by
      field_simp [hdx_ord.1]; ring
    rw [h1]; linear_combination hEq₂ + hEq₁
  have hconst_int : v.leO 0 (A * x₁ + 2 * B - x₁ ^ 3) := by
    have h1 : v.leO 0 (A * x₁) := v.leO_of_le (by omega) (v.leO_mul hA_int hx₁)
    have h2 : v.leO 0 (2 * B) := v.leO_of_le (by omega) (v.leO_mul (v.leO_natCast 2) hB_int)
    have h3 : v.leO 0 (x₁ ^ 3) := v.leO_of_le (by omega) (v.leO_pow hx₁ 3)
    exact v.leO_sub (v.leO_add h1 h2) h3
  have hnum_x_le : v.leO (-3 * r) ((x₂ - x₁) ^ 2 * (x₃ - x₁)) := by
    rw [hnum_x]
    have hx₂_le : v.leO (-2 * r) x₂ := Or.inr (le_of_eq hox₂.symm)
    have hy₂_le : v.leO (-3 * r) y₂ := Or.inr (le_of_eq hoy₂.symm)
    refine v.leO_add (v.leO_add (v.leO_sub ?_ ?_) ?_) (v.leO_of_le (by omega) hconst_int)
    · exact v.leO_of_le (by omega) (v.leO_mul (v.leO_mul (v.leO_natCast 3) (v.leO_pow hx₁ 2)) hx₂_le)
    · exact v.leO_of_le (by omega) (v.leO_mul (v.leO_mul (v.leO_natCast 2) hy₁) hy₂_le)
    · exact v.leO_of_le (by omega) (v.leO_mul hA_int hx₂_le)
  have hx₃_sub_le : v.leO r (x₃ - x₁) := by
    by_cases h0 : x₃ - x₁ = 0
    · exact Or.inl h0
    · right
      have hprod := hnum_x_le.resolve_left (mul_ne_zero (pow_ne_zero 2 hdx_ord.1) h0)
      rw [v.ord_mul (pow_ne_zero 2 hdx_ord.1) h0, v.ord_pow hdx_ord.1 2, hdx_ord.2] at hprod
      omega
  have hx₃_int : v.leO 0 x₃ := by
    have : x₃ = x₁ + (x₃ - x₁) := by ring
    rw [this]; exact v.leO_add hx₁ (v.leO_of_le (by omega) hx₃_sub_le)
  have hnum_y : (x₂ - x₁) ^ 3 * (y₃ - y₁) =
      2 * y₁ * (3 * x₁ * x₂ ^ 2 - 3 * x₁ ^ 2 * x₂ + x₁ ^ 3 + A * x₂ + B) - 2 * y₁ ^ 2 * y₂ -
      (y₂ - y₁) * (3 * x₁ ^ 2 * x₂ + A * x₂ + (A * x₁ + 2 * B - x₁ ^ 3)) := by
    have h1 : (x₂ - x₁) ^ 3 * (y₃ - y₁) =
        -(y₂ - y₁) * ((x₂ - x₁) ^ 2 * (x₃ - x₁)) - 2 * y₁ * (x₂ - x₁) ^ 3 := by
      rw [hy₃_f, hlam]; field_simp [hdx_ord.1]; ring
    rw [h1, hnum_x]
    linear_combination 2 * y₁ * hEq₂
  have hnum_y_le : v.leO (-5 * r) ((x₂ - x₁) ^ 3 * (y₃ - y₁)) := by
    rw [hnum_y]
    have hx₂_le : v.leO (-2 * r) x₂ := Or.inr (le_of_eq hox₂.symm)
    have hy₂_le : v.leO (-3 * r) y₂ := Or.inr (le_of_eq hoy₂.symm)
    have hdy_le : v.leO (-3 * r) (y₂ - y₁) := v.leO_sub hy₂_le (v.leO_of_le (by omega) hy₁)
    refine v.leO_sub (v.leO_sub ?_ ?_) ?_
    · have hinner : v.leO (-4 * r) (3 * x₁ * x₂ ^ 2 - 3 * x₁ ^ 2 * x₂ + x₁ ^ 3 + A * x₂ + B) := by
        refine v.leO_add (v.leO_add (v.leO_add (v.leO_sub ?_ ?_) ?_) ?_) (v.leO_of_le (by omega) hB_int)
        · exact v.leO_of_le (by omega) (v.leO_mul (v.leO_mul (v.leO_natCast 3) hx₁) (v.leO_pow hx₂_le 2))
        · exact v.leO_of_le (by omega) (v.leO_mul (v.leO_mul (v.leO_natCast 3) (v.leO_pow hx₁ 2)) hx₂_le)
        · exact v.leO_of_le (by omega) (v.leO_pow hx₁ 3)
        · exact v.leO_of_le (by omega) (v.leO_mul hA_int hx₂_le)
      exact v.leO_of_le (by omega) (v.leO_mul (v.leO_mul (v.leO_natCast 2) hy₁) hinner)
    · exact v.leO_of_le (by omega) (v.leO_mul (v.leO_mul (v.leO_natCast 2) (v.leO_pow hy₁ 2)) hy₂_le)
    · have hfac : v.leO (-2 * r) (3 * x₁ ^ 2 * x₂ + A * x₂ + (A * x₁ + 2 * B - x₁ ^ 3)) := by
        refine v.leO_add (v.leO_add ?_ ?_) (v.leO_of_le (by omega) hconst_int)
        · exact v.leO_of_le (by omega) (v.leO_mul (v.leO_mul (v.leO_natCast 3) (v.leO_pow hx₁ 2)) hx₂_le)
        · exact v.leO_of_le (by omega) (v.leO_mul hA_int hx₂_le)
      exact v.leO_of_le (by omega) (v.leO_mul hdy_le hfac)
  have hy₃_sub_le : v.leO r (y₃ - y₁) := by
    by_cases h0 : y₃ - y₁ = 0
    · exact Or.inl h0
    · right
      have hprod := hnum_y_le.resolve_left (mul_ne_zero (pow_ne_zero 3 hdx_ord.1) h0)
      rw [v.ord_mul (pow_ne_zero 3 hdx_ord.1) h0, v.ord_pow hdx_ord.1 3, hdx_ord.2] at hprod
      omega
  have hy₃_int : v.leO 0 y₃ := by
    have : y₃ = y₁ + (y₃ - y₁) := by ring
    rw [this]; exact v.leO_add hy₁ (v.leO_of_le (by omega) hy₃_sub_le)
  exact ⟨hx12, hx₃_int, hy₃_int,
    v.res_eq_of_sub_leO1 hx₃_int hx₁ (v.leO_of_le (by omega) hx₃_sub_le),
    v.res_eq_of_sub_leO1 hy₃_int hy₁ (v.leO_of_le (by omega) hy₃_sub_le)⟩

/-- Full reduction homomorphism `redPtHom : E(L) →+ (redCurve v E)(k)`. -/
noncomputable def redPtHom
    (ha₁ : E.a₁ = 0) (ha₂ : E.a₂ = 0) (ha₃ : E.a₃ = 0)
    (hA_int : v.leO 0 E.a₄) (hB_int : v.leO 0 E.a₆)
    (hEll_red : (redCurve v E).IsElliptic)
    (h2k : (2 : k) ≠ 0) :
    E.Point →+ (redCurve v E).Point where
  toFun := redPtFun v E ha₁ ha₂ ha₃ hA_int hB_int hEll_red
  map_zero' := rfl
  map_add' P Q := by
    have h2L : (2 : L) ≠ 0 := (ord_nat_eq_zero v h2k).1
    have hred_neg : ∀ R : E.Point, redPtFun v E ha₁ ha₂ ha₃ hA_int hB_int hEll_red (-R) =
        -(redPtFun v E ha₁ ha₂ ha₃ hA_int hB_int hEll_red R) := by
      intro R
      cases R with
      | zero => change redPtFun v E ha₁ ha₂ ha₃ hA_int hB_int hEll_red (-0) = -0; rw [neg_zero, neg_zero]; rfl
      | some x y h =>
        rw [Affine.Point.neg_some]
        dsimp only [redPtFun]
        have hny : E.negY x y = -y := short_negY E ha₁ ha₃ x y
        by_cases hxy : v.leO 0 x ∧ v.leO 0 y
        · have hxy' : v.leO 0 x ∧ v.leO 0 (E.negY x y) := ⟨hxy.1, hny ▸ v.leO_neg hxy.2⟩
          rw [dif_pos hxy, dif_pos hxy', Affine.Point.neg_some, Affine.Point.some.injEq]
          exact ⟨rfl, by rw [redCurve_negY, hny, v.res_neg hxy.2]⟩
        · have hxy' : ¬(v.leO 0 x ∧ v.leO 0 (E.negY x y)) := fun h' ↦
            hxy ⟨h'.1, by rw [hny] at h'; simpa using v.leO_neg h'.2⟩
          rw [dif_neg hxy, dif_neg hxy', neg_zero]
    rcases P with _ | ⟨x₁, y₁, h₁⟩
    · rw [← Affine.Point.zero_def, zero_add]; exact (zero_add _).symm
    · rcases Q with _ | ⟨x₂, y₂, h₂⟩
      · rw [← Affine.Point.zero_def, add_zero]; exact (add_zero _).symm
      · by_cases hxy_neg : x₁ = x₂ ∧ y₁ = E.negY x₂ y₂
        · have hPnegQ : Affine.Point.some x₁ y₁ h₁ = -(Affine.Point.some x₂ y₂ h₂) := by
            rw [Affine.Point.neg_some, Affine.Point.some.injEq]; exact hxy_neg
          rw [hPnegQ, neg_add_cancel, hred_neg, neg_add_cancel]; rfl
        · have hnot_neg : ¬(x₁ = x₂ ∧ y₁ = -y₂) := by
            rwa [← short_negY E ha₁ ha₃]
          have hEq₁ := (short_eq_iff E ha₁ ha₂ ha₃ x₁ y₁).mp h₁.1
          have hEq₂ := (short_eq_iff E ha₁ ha₂ ha₃ x₂ y₂).mp h₂.1
          rw [Affine.Point.add_some hxy_neg]
          set lam := E.slope x₁ x₂ y₁ y₂
          set x₃ := E.addX x₁ x₂ lam
          set y₃ := E.addY x₁ x₂ y₁ lam
          rcases point_ord_dichotomy v E hA_int hB_int hEq₁ with
            ⟨hx₁, hy₁⟩ | ⟨hx₁_ne, hy₁_ne, r₁, hr₁, hox₁, hoy₁⟩ <;>
          rcases point_ord_dichotomy v E hA_int hB_int hEq₂ with
            ⟨hx₂, hy₂⟩ | ⟨hx₂_ne, hy₂_ne, r₂, hr₂, hox₂, hoy₂⟩
          · -- Case 2: both integral!
            have hint1 : v.leO 0 x₁ ∧ v.leO 0 y₁ := ⟨hx₁, hy₁⟩
            have hint2 : v.leO 0 x₂ ∧ v.leO 0 y₂ := ⟨hx₂, hy₂⟩
            simp only [redPtFun, dif_pos hint1, dif_pos hint2]
            by_cases hbar_neg : v.res x₁ = v.res x₂ ∧ v.res y₁ = (redCurve v E).negY (v.res x₂) (v.res y₂)
            · rw [Affine.Point.add_of_Y_eq hbar_neg.1 hbar_neg.2]
              rw [redCurve_negY] at hbar_neg
              have hnot_int : ¬(v.leO 0 x₃ ∧ v.leO 0 y₃) := by
                intro ⟨hx₃_le, _⟩
                have hlam_neg : lam ≠ 0 ∧ v.ord lam < 0 := by
                  have hderiv_ne : 3 * (v.res x₁) ^ 2 + v.res E.a₄ ≠ 0 →
                      (3 * x₁ ^ 2 + E.a₄ ≠ 0 ∧ v.ord (3 * x₁ ^ 2 + E.a₄) = 0) := fun hne ↦ by
                    have hx1sq : v.leO 0 (x₁ ^ 2) := v.leO_of_le (by omega) (v.leO_pow hx₁ 2)
                    have h3x1sq : v.leO 0 (3 * x₁ ^ 2) := v.leO_of_le (by omega) (v.leO_mul (v.leO_natCast 3) hx1sq)
                    have hle : v.leO 0 (3 * x₁ ^ 2 + E.a₄) := v.leO_add h3x1sq hA_int
                    refine v.ord_eq_zero_of_res_ne_zero hle ?_
                    rw [v.res_add h3x1sq hA_int]
                    have hres3 : v.res (3 * x₁ ^ 2) = 3 * (v.res x₁) ^ 2 := by
                      have h1 := v.res_mul (v.leO_natCast 3) hx1sq
                      rw [v.res_natCast, v.res_pow hx₁ 2] at h1
                      simpa only [Nat.cast_ofNat] using h1
                    rw [hres3]; exact hne
                  have hns_red : v.res y₁ = 0 → 3 * (v.res x₁) ^ 2 + v.res E.a₄ ≠ 0 := by
                    intro hy0
                    have hEq_r : (redCurve v E).Equation (v.res x₁) (v.res y₁) := by
                      rw [redCurve_eq_iff]
                      have hx1c : v.leO 0 (x₁ ^ 3) := v.leO_of_le (by omega) (v.leO_pow hx₁ 3)
                      have hAx1 : v.leO 0 (E.a₄ * x₁) := v.leO_of_le (by omega) (v.leO_mul hA_int hx₁)
                      have h := congrArg v.res hEq₁
                      rw [v.res_pow hy₁ 2, v.res_add (v.leO_add hx1c hAx1) hB_int,
                        v.res_add hx1c hAx1, v.res_pow hx₁ 3, v.res_mul hA_int hx₁] at h
                      exact h
                    have hns := (Affine.equation_iff_nonsingular_of_Δ_ne_zero
                      (WeierstrassCurve.isUnit_Δ (W := redCurve v E)).ne_zero).mp hEq_r
                    intro h30
                    rw [Affine.nonsingular_iff] at hns
                    rcases hns.2 with hpx | hpy
                    · apply hpx
                      simp only [redCurve, zero_mul]
                      linear_combination -h30
                    · apply hpy
                      simp only [redCurve, zero_mul, hy0]
                      ring
                  by_cases hx12 : x₁ = x₂
                  · have hy12 : y₁ = y₂ := by
                      have hfac : (y₁ - y₂) * (y₁ + y₂) = 0 := by
                        rw [hx12] at hEq₁; linear_combination hEq₁ - hEq₂
                      rcases mul_eq_zero.mp hfac with h0 | h0
                      · exact sub_eq_zero.mp h0
                      · exact absurd ⟨hx12, eq_neg_of_add_eq_zero_left h0⟩ hnot_neg
                    have hres_y1 : v.res y₁ = 0 := by
                      have h2y : 2 * v.res y₁ = 0 := by rw [← hy12] at hbar_neg; linear_combination hbar_neg.2
                      exact (mul_eq_zero.mp h2y).resolve_left h2k
                    have hnum := hderiv_ne (hns_red hres_y1)
                    have hden_ne : y₁ - E.negY x₂ y₂ ≠ 0 := fun h0 ↦ hxy_neg ⟨hx12, sub_eq_zero.mp h0⟩
                    have hden_eq : y₁ - E.negY x₁ y₁ = 2 * y₁ := by rw [short_negY E ha₁ ha₃]; ring
                    have h2y1_ne : 2 * y₁ ≠ 0 := by rw [← hden_eq, hx12, hy12]; rwa [hy12] at hden_ne
                    have h2y1_pos : 0 < v.ord (2 * y₁) := by
                      have hle : v.leO 0 (2 * y₁) := v.leO_of_le (by omega) (v.leO_mul (v.leO_natCast 2) hy₁)
                      have hres0 : v.res (2 * y₁) = 0 := by
                        have h1 := v.res_mul (v.leO_natCast 2) hy₁
                        rw [v.res_natCast, hres_y1, mul_zero] at h1
                        simpa only [Nat.cast_ofNat] using h1
                      exact ((v.res_eq_zero_iff hle).mp hres0).resolve_left h2y1_ne
                    have hlam_eq : lam = (3 * x₁ ^ 2 + E.a₄) / (2 * y₁) := by
                      unfold lam Affine.slope
                      rw [if_pos hx12, if_neg (fun h ↦ hxy_neg ⟨hx12, h⟩), hden_eq]
                      simp only [ha₁, ha₂]; congr 1; ring
                    rw [hlam_eq]
                    exact ⟨div_ne_zero hnum.1 h2y1_ne, by rw [v.ord_div hnum.1 h2y1_ne, hnum.2]; omega⟩
                  · have hdx_ne : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx12
                    have hdx_pos : 0 < v.ord (x₁ - x₂) := by
                      have hres0 : v.res (x₁ - x₂) = 0 := by rw [v.res_sub hx₁ hx₂, hbar_neg.1, sub_self]
                      exact ((v.res_eq_zero_iff (v.leO_sub hx₁ hx₂)).mp hres0).resolve_left hdx_ne
                    have hlam_eq : lam = (y₁ - y₂) / (x₁ - x₂) := by unfold lam Affine.slope; rw [if_neg hx12]
                    by_cases hy0 : v.res y₁ = 0
                    · have hres_y2 : v.res y₂ = 0 := by
                        have h := hbar_neg.2; rw [hy0] at h; exact neg_eq_zero.mp h.symm
                      have hle1 : v.leO 0 (x₁ ^ 2) := v.leO_of_le (by omega) (v.leO_pow hx₁ 2)
                      have hle2 : v.leO 0 (x₁ * x₂) := v.leO_of_le (by omega) (v.leO_mul hx₁ hx₂)
                      have hle3 : v.leO 0 (x₂ ^ 2) := v.leO_of_le (by omega) (v.leO_pow hx₂ 2)
                      have hnum_le : v.leO 0 (x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + E.a₄) :=
                        v.leO_add (v.leO_add (v.leO_add hle1 hle2) hle3) hA_int
                      have hnum_res : v.res (x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + E.a₄) =
                          3 * (v.res x₁) ^ 2 + v.res E.a₄ := by
                        rw [v.res_add (v.leO_add (v.leO_add hle1 hle2) hle3) hA_int,
                          v.res_add (v.leO_add hle1 hle2) hle3, v.res_add hle1 hle2,
                          v.res_pow hx₁ 2, v.res_mul hx₁ hx₂, v.res_pow hx₂ 2, ← hbar_neg.1]; ring
                      have hnum := v.ord_eq_zero_of_res_ne_zero hnum_le (by rw [hnum_res]; exact hns_red hy0)
                      have hysum_ne : y₁ + y₂ ≠ 0 := by
                        intro h0
                        have hprod : (y₁ - y₂) * (y₁ + y₂) = (x₁ - x₂) * (x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + E.a₄) := by
                          linear_combination hEq₁ - hEq₂
                        rw [h0, mul_zero] at hprod
                        exact mul_ne_zero hdx_ne hnum.1 hprod.symm
                      have hysum_pos : 0 < v.ord (y₁ + y₂) := by
                        have hres0 : v.res (y₁ + y₂) = 0 := by rw [v.res_add hy₁ hy₂, hy0, hres_y2, add_zero]
                        exact ((v.res_eq_zero_iff (v.leO_add hy₁ hy₂)).mp hres0).resolve_left hysum_ne
                      have hlam_alt : lam = (x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + E.a₄) / (y₁ + y₂) := by
                        rw [hlam_eq, div_eq_div_iff hdx_ne hysum_ne]; linear_combination hEq₁ - hEq₂
                      rw [hlam_alt]
                      exact ⟨div_ne_zero hnum.1 hysum_ne, by rw [v.ord_div hnum.1 hysum_ne, hnum.2]; omega⟩
                    · have hdy_res : v.res (y₁ - y₂) ≠ 0 := by
                        rw [v.res_sub hy₁ hy₂, hbar_neg.2, show -v.res y₂ - v.res y₂ = -2 * v.res y₂ by ring]
                        have hy2_ne : v.res y₂ ≠ 0 := fun h0 ↦ hy0 (by rw [hbar_neg.2, h0, neg_zero])
                        exact mul_ne_zero (neg_ne_zero.mpr h2k) hy2_ne
                      have hdy := v.ord_eq_zero_of_res_ne_zero (v.leO_sub hy₁ hy₂) hdy_res
                      rw [hlam_eq]
                      exact ⟨div_ne_zero hdy.1 hdx_ne, by rw [v.ord_div hdy.1 hdx_ne, hdy.2]; omega⟩
                have hx₃_f : x₃ = lam ^ 2 + (-(x₁ + x₂)) := by
                  unfold x₃ Affine.addX; simp only [ha₁, ha₂]; ring
                have hox₃ := v.ord_add_eq_left (pow_ne_zero 2 hlam_neg.1) (by
                  rw [v.ord_pow hlam_neg.1 2]
                  exact v.leO_of_le (by omega) (v.leO_neg (v.leO_add hx₁ hx₂)))
                rw [← hx₃_f] at hox₃
                have := hx₃_le.resolve_left hox₃.1
                rw [hox₃.2, v.ord_pow hlam_neg.1 2] at this; omega
              rw [dif_neg hnot_int]
            · rw [Affine.Point.add_some hbar_neg]
              have hlam_int_res : v.leO 0 lam ∧
                  v.res lam = (redCurve v E).slope (v.res x₁) (v.res x₂) (v.res y₁) (v.res y₂) := by
                by_cases hbx : v.res x₁ = v.res x₂
                · have hby_ne_neg : v.res y₁ ≠ -v.res y₂ := fun h ↦
                    hbar_neg ⟨hbx, by rw [redCurve_negY]; exact h⟩
                  have hby_eq : v.res y₁ = v.res y₂ := by
                    have h1 := congrArg v.res hEq₁
                    have h2 := congrArg v.res hEq₂
                    have hres_rhs : ∀ {x : L}, v.leO 0 x →
                        v.res (x ^ 3 + E.a₄ * x + E.a₆) = (v.res x) ^ 3 + v.res E.a₄ * v.res x + v.res E.a₆ := by
                      intro x hx
                      have hxc : v.leO 0 (x ^ 3) := v.leO_of_le (by omega) (v.leO_pow hx 3)
                      have hAx : v.leO 0 (E.a₄ * x) := v.leO_of_le (by omega) (v.leO_mul hA_int hx)
                      rw [v.res_add (v.leO_add hxc hAx) hB_int, v.res_add hxc hAx,
                        v.res_pow hx 3, v.res_mul hA_int hx]
                    rw [v.res_pow hy₁ 2, hres_rhs hx₁] at h1
                    rw [v.res_pow hy₂ 2, hres_rhs hx₂] at h2
                    rw [hbx] at h1
                    have hfac : (v.res y₁ - v.res y₂) * (v.res y₁ + v.res y₂) = 0 := by
                      linear_combination h1 - h2
                    rcases mul_eq_zero.mp hfac with h0 | h0
                    · exact sub_eq_zero.mp h0
                    · exact absurd (eq_neg_of_add_eq_zero_left h0) hby_ne_neg
                  have hysum_res : v.res (y₁ + y₂) ≠ 0 := by
                    rw [v.res_add hy₁ hy₂]; intro h0; exact hby_ne_neg (eq_neg_of_add_eq_zero_left h0)
                  have hysum := v.ord_eq_zero_of_res_ne_zero (v.leO_add hy₁ hy₂) hysum_res
                  have hle1 : v.leO 0 (x₁ ^ 2) := v.leO_of_le (by omega) (v.leO_pow hx₁ 2)
                  have hle2 : v.leO 0 (x₁ * x₂) := v.leO_of_le (by omega) (v.leO_mul hx₁ hx₂)
                  have hle3 : v.leO 0 (x₂ ^ 2) := v.leO_of_le (by omega) (v.leO_pow hx₂ 2)
                  have hnum_le : v.leO 0 (x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + E.a₄) :=
                    v.leO_add (v.leO_add (v.leO_add hle1 hle2) hle3) hA_int
                  have hlam_alt : lam = (x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + E.a₄) / (y₁ + y₂) := by
                    unfold lam Affine.slope
                    by_cases hx12 : x₁ = x₂
                    · rw [if_pos hx12, if_neg (fun h ↦ hxy_neg ⟨hx12, h⟩), short_negY E ha₁ ha₃]
                      simp only [ha₁, ha₂]
                      have hy12 : y₁ = y₂ := by
                        have hfac : (y₁ - y₂) * (y₁ + y₂) = 0 := by
                          rw [hx12] at hEq₁; linear_combination hEq₁ - hEq₂
                        exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right hysum.1)
                      rw [hx12, hy12]; congr 1 <;> ring
                    · rw [if_neg hx12, div_eq_div_iff (sub_ne_zero.mpr hx12) hysum.1]
                      linear_combination hEq₁ - hEq₂
                  have hlam_le : v.leO 0 lam := by
                    rw [hlam_alt]
                    by_cases h0 : x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + E.a₄ = 0
                    · left; simp [h0]
                    · right; rw [v.ord_div h0 hysum.1, hysum.2, sub_zero]; exact hnum_le.resolve_left h0
                  refine ⟨hlam_le, ?_⟩
                  rw [hlam_alt, v.res_div hnum_le hysum.1 hysum.2]
                  unfold Affine.slope
                  rw [if_pos hbx, if_neg (fun h ↦ hbar_neg ⟨hbx, h⟩), redCurve_negY]
                  simp only [redCurve]
                  have hnum_r : v.res (x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + E.a₄) = 3 * (v.res x₁) ^ 2 + v.res E.a₄ := by
                    rw [v.res_add (v.leO_add (v.leO_add hle1 hle2) hle3) hA_int,
                      v.res_add (v.leO_add hle1 hle2) hle3, v.res_add hle1 hle2,
                      v.res_pow hx₁ 2, v.res_mul hx₁ hx₂, v.res_pow hx₂ 2, ← hbx]; ring
                  rw [hnum_r, v.res_add hy₁ hy₂, ← hby_eq]
                  congr 1 <;> ring
                · have hdx_res : v.res (x₁ - x₂) ≠ 0 := by
                    rw [v.res_sub hx₁ hx₂]; exact sub_ne_zero.mpr hbx
                  have hdx := v.ord_eq_zero_of_res_ne_zero (v.leO_sub hx₁ hx₂) hdx_res
                  have hx12 : x₁ ≠ x₂ := sub_ne_zero.mp hdx.1
                  have hlam_eq : lam = (y₁ - y₂) / (x₁ - x₂) := by unfold lam Affine.slope; rw [if_neg hx12]
                  have hlam_le : v.leO 0 lam := by
                    rw [hlam_eq]
                    by_cases h0 : y₁ - y₂ = 0
                    · left; simp [h0]
                    · right; rw [v.ord_div h0 hdx.1, hdx.2, sub_zero]
                      exact (v.leO_sub hy₁ hy₂).resolve_left h0
                  refine ⟨hlam_le, ?_⟩
                  rw [hlam_eq, v.res_div (v.leO_sub hy₁ hy₂) hdx.1 hdx.2,
                    v.res_sub hy₁ hy₂, v.res_sub hx₁ hx₂]
                  unfold Affine.slope; rw [if_neg hbx]
              have hx₃_f : x₃ = lam ^ 2 - x₁ - x₂ := by
                unfold x₃ Affine.addX; simp only [ha₁, ha₂]; ring
              have hy₃_f : y₃ = -lam * (x₃ - x₁) - y₁ := by
                unfold y₃ Affine.addY Affine.negAddY Affine.negY; simp only [ha₁, ha₃]; ring
              have hlamsq : v.leO 0 (lam ^ 2) := v.leO_of_le (by omega) (v.leO_pow hlam_int_res.1 2)
              have hx₃_le : v.leO 0 x₃ := by
                rw [hx₃_f]; exact v.leO_sub (v.leO_sub hlamsq hx₁) hx₂
              have hprod_le : v.leO 0 (-lam * (x₃ - x₁)) :=
                v.leO_of_le (by omega) (v.leO_mul (v.leO_neg hlam_int_res.1) (v.leO_sub hx₃_le hx₁))
              have hy₃_le : v.leO 0 y₃ := by rw [hy₃_f]; exact v.leO_sub hprod_le hy₁
              have hint3 : v.leO 0 (E.addX x₁ x₂ (E.slope x₁ x₂ y₁ y₂)) ∧
                  v.leO 0 (E.addY x₁ x₂ y₁ (E.slope x₁ x₂ y₁ y₂)) := ⟨hx₃_le, hy₃_le⟩
              rw [dif_pos hint3, Affine.Point.some.injEq]
              have hrx₃ : v.res x₃ = (redCurve v E).addX (v.res x₁) (v.res x₂)
                  ((redCurve v E).slope (v.res x₁) (v.res x₂) (v.res y₁) (v.res y₂)) := by
                rw [hx₃_f, v.res_sub (v.leO_sub hlamsq hx₁) hx₂, v.res_sub hlamsq hx₁,
                  v.res_pow hlam_int_res.1 2, hlam_int_res.2]
                unfold Affine.addX redCurve; ring
              refine ⟨hrx₃, ?_⟩
              change v.res y₃ = _
              rw [hy₃_f, v.res_sub hprod_le hy₁,
                v.res_mul (v.leO_neg hlam_int_res.1) (v.leO_sub hx₃_le hx₁), v.res_neg hlam_int_res.1,
                v.res_sub hx₃_le hx₁, hlam_int_res.2, hrx₃]
              unfold Affine.addY Affine.negAddY Affine.negY redCurve; ring
          · -- Case 3a: `P₁` integral, `P₂` in kernel!
            have hint1 : v.leO 0 x₁ ∧ v.leO 0 y₁ := ⟨hx₁, hy₁⟩
            have hnot2 : ¬(v.leO 0 x₂ ∧ v.leO 0 y₂) := fun ⟨hx₂, _⟩ ↦ by
              have := hx₂.resolve_left hx₂_ne; omega
            obtain ⟨_, hx₃_int, hy₃_int, hrx₃, hry₃⟩ :=
              integral_add_kernel_res v E ha₁ ha₂ ha₃ hA_int hB_int hEq₁ hEq₂ hx₁ hy₁ hr₂ hx₂_ne hy₂_ne hox₂ hoy₂
            have hint3 : v.leO 0 (E.addX x₁ x₂ (E.slope x₁ x₂ y₁ y₂)) ∧
                v.leO 0 (E.addY x₁ x₂ y₁ (E.slope x₁ x₂ y₁ y₂)) := ⟨hx₃_int, hy₃_int⟩
            dsimp only [redPtFun]
            rw [dif_pos hint1, dif_neg hnot2, dif_pos hint3, add_zero, Affine.Point.some.injEq]
            exact ⟨hrx₃, hry₃⟩
          · -- Case 3b: `P₁` in kernel, `P₂` integral!
            have hint2 : v.leO 0 x₂ ∧ v.leO 0 y₂ := ⟨hx₂, hy₂⟩
            have hnot1 : ¬(v.leO 0 x₁ ∧ v.leO 0 y₁) := fun ⟨hx₁, _⟩ ↦ by
              have := hx₁.resolve_left hx₁_ne; omega
            obtain ⟨hx21, hx₃_int, hy₃_int, hrx₃, hry₃⟩ :=
              integral_add_kernel_res v E ha₁ ha₂ ha₃ hA_int hB_int hEq₂ hEq₁ hx₂ hy₂ hr₁ hx₁_ne hy₁_ne hox₁ hoy₁
            have hxy_neg' : ¬(x₂ = x₁ ∧ y₂ = E.negY x₁ y₁) := fun hc ↦ hx21 hc.1
            have hcomm : Affine.Point.some (E.addX x₁ x₂ (E.slope x₁ x₂ y₁ y₂))
                  (E.addY x₁ x₂ y₁ (E.slope x₁ x₂ y₁ y₂)) (Affine.nonsingular_add h₁ h₂ hxy_neg) =
                Affine.Point.some (E.addX x₂ x₁ (E.slope x₂ x₁ y₂ y₁))
                  (E.addY x₂ x₁ y₂ (E.slope x₂ x₁ y₂ y₁)) (Affine.nonsingular_add h₂ h₁ hxy_neg') := by
              rw [← Affine.Point.add_some (h₁ := h₁) (h₂ := h₂) hxy_neg,
                ← Affine.Point.add_some (h₁ := h₂) (h₂ := h₁) hxy_neg', add_comm]
            have hcoords := Affine.Point.some.inj hcomm
            have hint3 : v.leO 0 (E.addX x₁ x₂ (E.slope x₁ x₂ y₁ y₂)) ∧
                v.leO 0 (E.addY x₁ x₂ y₁ (E.slope x₁ x₂ y₁ y₂)) :=
              ⟨hcoords.1.symm ▸ hx₃_int, hcoords.2.symm ▸ hy₃_int⟩
            dsimp only [redPtFun]
            rw [dif_neg hnot1, dif_pos hint2, dif_pos hint3, zero_add, Affine.Point.some.injEq]
            exact ⟨by rw [hcoords.1]; exact hrx₃, by rw [hcoords.2]; exact hry₃⟩
          · -- Case 4: BOTH in kernel!
            have hnot1 : ¬(v.leO 0 x₁ ∧ v.leO 0 y₁) := fun ⟨hx₁, _⟩ ↦ by
              have := hx₁.resolve_left hx₁_ne; omega
            have hnot2 : ¬(v.leO 0 x₂ ∧ v.leO 0 y₂) := fun ⟨hx₂, _⟩ ↦ by
              have := hx₂.resolve_left hx₂_ne; omega
            obtain ⟨hx₃_ne, _, hox₃_neg, _⟩ :=
              kernel_add_mem_and_t_congr v E ha₁ ha₂ ha₃ hA_int hB_int h2L hEq₁ hEq₂
                hr₁ hr₂ hx₁_ne hy₁_ne hx₂_ne hy₂_ne hox₁ hoy₁ hox₂ hoy₂ hnot_neg
            have hnot3 : ¬(v.leO 0 (E.addX x₁ x₂ (E.slope x₁ x₂ y₁ y₂)) ∧
                v.leO 0 (E.addY x₁ x₂ y₁ (E.slope x₁ x₂ y₁ y₂))) := fun ⟨hx₃, _⟩ ↦ by
              have := hx₃.resolve_left hx₃_ne; omega
            dsimp only [redPtFun]
            rw [dif_neg hnot1, dif_neg hnot2, dif_neg hnot3, add_zero]

/-- Injectivity of `redPtHom` on 5-torsion when `2, 5 ≠ 0` in the residue field `k`! -/
lemma redPtHom_inj_fiveTorsion
    (ha₁ : E.a₁ = 0) (ha₂ : E.a₂ = 0) (ha₃ : E.a₃ = 0)
    (hA_int : v.leO 0 E.a₄) (hB_int : v.leO 0 E.a₆)
    (hEll_red : (redCurve v E).IsElliptic)
    (h2k : (2 : k) ≠ 0) (h5k : (5 : k) ≠ 0)
    (P : E.Point) (h5P : 5 • P = 0)
    (hred0 : redPtHom v E ha₁ ha₂ ha₃ hA_int hB_int hEll_red h2k P = 0) :
    P = 0 := by
  have h2L : (2 : L) ≠ 0 := (ord_nat_eq_zero v h2k).1
  cases P with
  | zero => rfl
  | some x y h =>
    exfalso
    have hnot_int : ¬(v.leO 0 x ∧ v.leO 0 y) := by
      intro hint
      change redPtFun v E ha₁ ha₂ ha₃ hA_int hB_int hEll_red (Affine.Point.some x y h) = 0 at hred0
      simp only [redPtFun, dif_pos hint] at hred0
      cases hred0
    have hEq := (short_eq_iff E ha₁ ha₂ ha₃ x y).mp h.1
    rcases point_ord_dichotomy v E hA_int hB_int hEq with hint | ⟨hx_ne, hy_ne, r, hr, hox, hoy⟩
    · exact hnot_int hint
    set t := -x / y
    have ht_ne : t ≠ 0 := div_ne_zero (neg_ne_zero.mpr hx_ne) hy_ne
    have hot : v.ord t = r := by
      unfold t; rw [v.ord_div (neg_ne_zero.mpr hx_ne) hy_ne, v.ord_neg, hox, hoy]; omega
    have hstep : ∀ {c₁ c₂ : ℕ} {Q₁ Q₂ : E.Point} {x₁ y₁ x₂ y₂ : L}
        {h₁ : E.Nonsingular x₁ y₁} {h₂ : E.Nonsingular x₂ y₂},
        Q₁ = Affine.Point.some x₁ y₁ h₁ → Q₂ = Affine.Point.some x₂ y₂ h₂ →
        ((c₁ + c₂ : ℕ) : k) ≠ 0 →
        (x₁ ≠ 0 ∧ y₁ ≠ 0 ∧ v.ord x₁ = -2 * r ∧ v.ord y₁ = -3 * r) →
        (x₂ ≠ 0 ∧ y₂ ≠ 0 ∧ v.ord x₂ = -2 * r ∧ v.ord y₂ = -3 * r) →
        v.leO (r + 1) ((-x₁ / y₁) - (c₁ : L) * t) →
        v.leO (r + 1) ((-x₂ / y₂) - (c₂ : L) * t) →
        ∃ (x₃ y₃ : L) (h₃ : E.Nonsingular x₃ y₃),
          Q₁ + Q₂ = Affine.Point.some x₃ y₃ h₃ ∧
          x₃ ≠ 0 ∧ y₃ ≠ 0 ∧ v.ord x₃ = -2 * r ∧ v.ord y₃ = -3 * r ∧
          v.leO (r + 1) ((-x₃ / y₃) - ((c₁ + c₂ : ℕ) : L) * t) := by
      intro c₁ c₂ Q₁ Q₂ x₁ y₁ x₂ y₂ h₁ h₂ hQ₁ hQ₂ hc₁₂ hox₁ hox₂ ht₁ ht₂
      have hc12_ord := ord_nat_eq_zero v hc₁₂
      have hnot_neg : ¬(x₁ = x₂ ∧ y₁ = -y₂) := by
        rintro ⟨rfl, rfl⟩
        have ht12_zero : (-x₁ / (-y₂)) + (-x₁ / y₂) = 0 := by field_simp [hox₂.2.1]; ring
        have hsum_le : v.leO (r + 1) (((-x₁ / (-y₂)) + (-x₁ / y₂)) - ((c₁ + c₂ : ℕ) : L) * t) := by
          have : ((-x₁ / (-y₂)) + (-x₁ / y₂)) - ((c₁ + c₂ : ℕ) : L) * t =
              ((-x₁ / (-y₂)) - (c₁ : L) * t) + ((-x₁ / y₂) - (c₂ : L) * t) := by push_cast; ring
          rw [this]; exact v.leO_add ht₁ ht₂
        rw [ht12_zero, zero_sub] at hsum_le
        have hneg_le := v.leO_neg hsum_le
        rw [neg_neg] at hneg_le
        have hne : ((c₁ + c₂ : ℕ) : L) * t ≠ 0 := mul_ne_zero hc12_ord.1 ht_ne
        have hge := hneg_le.resolve_left hne
        rw [v.ord_mul hc12_ord.1 ht_ne, hc12_ord.2, hot] at hge; omega
      have hxy_neg : ¬(x₁ = x₂ ∧ y₁ = E.negY x₂ y₂) := by rwa [short_negY E ha₁ ha₃]
      have hEq₁ := (short_eq_iff E ha₁ ha₂ ha₃ x₁ y₁).mp h₁.1
      have hEq₂ := (short_eq_iff E ha₁ ha₂ ha₃ x₂ y₂).mp h₂.1
      obtain ⟨hx₃_ne, hy₃_ne, hox₃_neg, hcongr⟩ :=
        kernel_add_mem_and_t_congr v E ha₁ ha₂ ha₃ hA_int hB_int h2L hEq₁ hEq₂
          hr hr hox₁.1 hox₁.2.1 hox₂.1 hox₂.2.1 hox₁.2.2.1 hox₁.2.2.2 hox₂.2.2.1 hox₂.2.2.2 hnot_neg
      set lam := E.slope x₁ x₂ y₁ y₂
      set x₃ := E.addX x₁ x₂ lam
      set y₃ := E.addY x₁ x₂ y₁ lam
      have ht₃_le : v.leO (r + 1) ((-x₃ / y₃) - ((c₁ + c₂ : ℕ) : L) * t) := by
        have hid : (-x₃ / y₃) - ((c₁ + c₂ : ℕ) : L) * t =
            ((-x₃ / y₃) - ((-x₁ / y₁) + (-x₂ / y₂))) +
            (((-x₁ / y₁) - (c₁ : L) * t) + ((-x₂ / y₂) - (c₂ : L) * t)) := by push_cast; ring
        rw [hid]
        exact v.leO_add (v.leO_of_le (by simp only [min_self]; omega) hcongr) (v.leO_add ht₁ ht₂)
      have hot₃ : v.ord (-x₃ / y₃) = r := by
        have hmain_ne : ((c₁ + c₂ : ℕ) : L) * t ≠ 0 := mul_ne_zero hc12_ord.1 ht_ne
        have hmain_ord : v.ord (((c₁ + c₂ : ℕ) : L) * t) = r := by
          rw [v.ord_mul hc12_ord.1 ht_ne, hc12_ord.2, hot, zero_add]
        have heq : -x₃ / y₃ = ((c₁ + c₂ : ℕ) : L) * t + ((-x₃ / y₃) - ((c₁ + c₂ : ℕ) : L) * t) := by ring
        rw [heq]
        have h := v.ord_add_eq_left hmain_ne (by rw [hmain_ord]; exact ht₃_le)
        rw [h.2, hmain_ord]
      have hEq₃ := (short_eq_iff E ha₁ ha₂ ha₃ x₃ y₃).mp (Affine.nonsingular_add h₁ h₂ hxy_neg).1
      rcases point_ord_dichotomy v E hA_int hB_int hEq₃ with ⟨hx₃_le, _⟩ | ⟨_, _, r₃, hr₃, hox₃, hoy₃⟩
      · exfalso; have := hx₃_le.resolve_left hx₃_ne; omega
      · have hr₃_eq : r₃ = r := by
          rw [v.ord_div (neg_ne_zero.mpr hx₃_ne) hy₃_ne, v.ord_neg, hox₃, hoy₃] at hot₃; omega
        subst hr₃_eq
        refine ⟨x₃, y₃, Affine.nonsingular_add h₁ h₂ hxy_neg, ?_, hx₃_ne, hy₃_ne, hox₃, hoy₃, ht₃_le⟩
        rw [hQ₁, hQ₂, Affine.Point.add_some hxy_neg]
    have h4k : ((4 : ℕ) : k) ≠ 0 := by
      have : ((4 : ℕ) : k) = 2 * 2 := by norm_num
      rw [this]; exact mul_ne_zero h2k h2k
    have h1_le : v.leO (r + 1) ((-x / y) - ((1 : ℕ) : L) * t) := by simp [t, DVRVal.leO]
    obtain ⟨x2, y2, h2, hQ2, hx2_ne, hy2_ne, hox2, hoy2, ht2⟩ :=
      hstep (c₁ := 1) (c₂ := 1) (Q₁ := Affine.Point.some x y h) (Q₂ := Affine.Point.some x y h)
        rfl rfl (by norm_num; exact h2k) ⟨hx_ne, hy_ne, hox, hoy⟩ ⟨hx_ne, hy_ne, hox, hoy⟩ h1_le h1_le
    obtain ⟨x4, y4, h4, hQ4, hx4_ne, hy4_ne, hox4, hoy4, ht4⟩ :=
      hstep (c₁ := 2) (c₂ := 2) (Q₁ := 2 • Affine.Point.some x y h) (Q₂ := 2 • Affine.Point.some x y h)
        (by rw [two_nsmul]; exact hQ2) (by rw [two_nsmul]; exact hQ2) (by norm_num; exact h4k)
        ⟨hx2_ne, hy2_ne, hox2, hoy2⟩ ⟨hx2_ne, hy2_ne, hox2, hoy2⟩ ht2 ht2
    obtain ⟨x5, y5, h5, hQ5, _, _, _, _, _⟩ :=
      hstep (c₁ := 4) (c₂ := 1) (Q₁ := 4 • Affine.Point.some x y h) (Q₂ := Affine.Point.some x y h)
        (by have : 4 • Affine.Point.some x y h = 2 • Affine.Point.some x y h + 2 • Affine.Point.some x y h := by abel
            rw [this]; exact hQ4) rfl (by norm_num; exact h5k)
        ⟨hx4_ne, hy4_ne, hox4, hoy4⟩ ⟨hx_ne, hy_ne, hox, hoy⟩ ht4 h1_le
    have h5eq : 5 • Affine.Point.some x y h = 4 • Affine.Point.some x y h + Affine.Point.some x y h := by abel
    rw [h5eq, hQ5] at h5P
    cases h5P

end ShortWeierstrassDVR

end AbstractDVRReduction

end Mod5Sec3

-- ============================================================================
-- Section 3b: Number-field DVR instantiation, Frobenius equivariance, and 5-torsion transfer
-- ============================================================================

namespace Mod5Sec3b

open WeierstrassCurve IsDedekindDomain NumberField Mod5Sec1 Mod5Sec23 Mod5Sec3
open scoped Classical

section FrobMap

/-- The `p`-th power Frobenius algebra endomorphism on `AlgebraicClosure (ZMod p)`. -/
noncomputable def frobAlgHom (p : ℕ) [Fact p.Prime] :
    AlgebraicClosure (ZMod p) →ₐ[ZMod p] AlgebraicClosure (ZMod p) :=
  { frobenius (AlgebraicClosure (ZMod p)) p with
    commutes' := fun r ↦ by
      change (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) r) ^ p = _
      rw [← map_pow, ZMod.pow_card] }

/-- Frobenius endomorphism on the point group of `W` over `AlgebraicClosure (ZMod p)`. -/
noncomputable def frobPtHom {p : ℕ} [Fact p.Prime] (W : WeierstrassCurve (ZMod p)) :
    (W.toAffine.baseChange (AlgebraicClosure (ZMod p))).Point →+
      (W.toAffine.baseChange (AlgebraicClosure (ZMod p))).Point :=
  Affine.Point.map (W' := W.toAffine) (frobAlgHom p)

lemma frobPtHom_some {p : ℕ} [Fact p.Prime] (W : WeierstrassCurve (ZMod p))
    {x y : AlgebraicClosure (ZMod p)}
    (h : (W.toAffine.baseChange (AlgebraicClosure (ZMod p))).Nonsingular x y) :
    frobPtHom W (Affine.Point.some x y h) =
      Affine.Point.some (x ^ p) (y ^ p)
        (((W.toAffine).baseChange_nonsingular (frobAlgHom p).injective x y).mpr h) :=
  rfl

lemma frobPtHom_injective {p : ℕ} [Fact p.Prime] (W : WeierstrassCurve (ZMod p)) :
    Function.Injective (frobPtHom W) := by
  intro P₁ P₂ h
  cases P₁ with
  | zero =>
    cases P₂ with
    | zero => rfl
    | some x₂ y₂ h₂ =>
      change Affine.Point.zero = Affine.Point.some _ _ _ at h
      cases h
  | some x₁ y₁ h₁ =>
    cases P₂ with
    | zero =>
      change Affine.Point.some _ _ _ = Affine.Point.zero at h
      cases h
    | some x₂ y₂ h₂ =>
      change Affine.Point.some (frobAlgHom p x₁) (frobAlgHom p y₁) _ =
        Affine.Point.some (frobAlgHom p x₂) (frobAlgHom p y₂) _ at h
      injection h with hx hy
      have hx' : x₁ = x₂ := (frobAlgHom p).injective hx
      have hy' : y₁ = y₂ := (frobAlgHom p).injective hy
      subst hx'; subst hy'; rfl

end FrobMap

section NumberFieldDVR

variable {L k : Type*} [Field L] [NumberField L] [Field k]

private noncomputable def ord_of_adicVal (w : HeightOneSpectrum (𝓞 L)) (x : L) : ℤ :=
  if hx : x = 0 then 0
  else -Multiplicative.toAdd (WithZero.unzero ((Valuation.ne_zero_iff (w.valuation L)).mpr hx))

private lemma adicVal_eq_ofAdd (w : HeightOneSpectrum (𝓞 L)) {x : L} (hx : x ≠ 0) :
    w.valuation L x = WithZero.coe (Multiplicative.ofAdd (-(ord_of_adicVal w x))) := by
  unfold ord_of_adicVal
  rw [dif_neg hx, neg_neg, ofAdd_toAdd, WithZero.coe_unzero]

private lemma adicVal_le_one_iff_ord (w : HeightOneSpectrum (𝓞 L)) (x : L) :
    w.valuation L x ≤ 1 ↔ x = 0 ∨ 0 ≤ ord_of_adicVal w x := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [adicVal_eq_ofAdd w hx]
    constructor
    · intro h
      right
      have h1 : Multiplicative.ofAdd (-ord_of_adicVal w x) ≤ Multiplicative.ofAdd (0 : ℤ) :=
        WithZero.coe_le_coe.mp h
      have h2 : -ord_of_adicVal w x ≤ 0 := Multiplicative.ofAdd_le.mp h1
      omega
    · rintro (rfl | h)
      · exact absurd rfl hx
      · exact WithZero.coe_le_coe.mpr
          (Multiplicative.ofAdd_le.mpr (by omega : -ord_of_adicVal w x ≤ (0 : ℤ)))

private lemma adicVal_lt_one_iff_ord (w : HeightOneSpectrum (𝓞 L)) (x : L) :
    w.valuation L x < 1 ↔ x = 0 ∨ 0 < ord_of_adicVal w x := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [adicVal_eq_ofAdd w hx]
    constructor
    · intro h
      right
      have h1 : Multiplicative.ofAdd (-ord_of_adicVal w x) < Multiplicative.ofAdd (0 : ℤ) :=
        WithZero.coe_lt_coe.mp h
      have h2 : -ord_of_adicVal w x < 0 := Multiplicative.ofAdd_lt.mp h1
      omega
    · rintro (rfl | h)
      · exact absurd rfl hx
      · exact WithZero.coe_lt_coe.mpr
          (Multiplicative.ofAdd_lt.mpr (by omega : -ord_of_adicVal w x < (0 : ℤ)))

private lemma adicVal_le_one_iff_exists_frac (w : HeightOneSpectrum (𝓞 L)) (x : L) :
    w.valuation L x ≤ 1 ↔ ∃ a b : 𝓞 L, b ∉ w.asIdeal ∧ x * (b : L) = (a : L) := by
  constructor
  · intro hv
    obtain ⟨n, d, hnd⟩ := HeightOneSpectrum.exists_primeCompl_mul_eq_of_integer (K := L) w x hv
    exact ⟨n, d.1, d.2, hnd⟩
  · rintro ⟨a, b, hb, hxb⟩
    have hb_val : w.valuation L (b : L) = 1 := by
      change w.valuation L (algebraMap (𝓞 L) L b) = 1
      rw [HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.intValuation_eq_one_iff]
      exact hb
    have hmul := congrArg (w.valuation L) hxb
    rw [map_mul, hb_val, mul_one] at hmul
    rw [hmul]
    exact HeightOneSpectrum.valuation_le_one w a

private noncomputable def res_of_hom (w : HeightOneSpectrum (𝓞 L)) (φ : 𝓞 L →+* k) (x : L) : k :=
  if h : ∃ a b : 𝓞 L, b ∉ w.asIdeal ∧ x * (b : L) = (a : L) then
    φ h.choose / φ h.choose_spec.choose
  else 0

omit [NumberField L] in
private lemma res_of_hom_eq_div (w : HeightOneSpectrum (𝓞 L)) (φ : 𝓞 L →+* k)
    (hker : ∀ a : 𝓞 L, φ a = 0 ↔ a ∈ w.asIdeal)
    {x : L} {a b : 𝓞 L} (hb : b ∉ w.asIdeal) (hxb : x * (b : L) = (a : L)) :
    res_of_hom w φ x = φ a / φ b := by
  have hex : ∃ a' b' : 𝓞 L, b' ∉ w.asIdeal ∧ x * (b' : L) = (a' : L) := ⟨a, b, hb, hxb⟩
  unfold res_of_hom
  rw [dif_pos hex]
  set a' := hex.choose
  set b' := hex.choose_spec.choose
  have hb' : b' ∉ w.asIdeal := hex.choose_spec.choose_spec.1
  have hxb' : x * (b' : L) = (a' : L) := hex.choose_spec.choose_spec.2
  have hφb : φ b ≠ 0 := fun h0 ↦ hb ((hker b).mp h0)
  have hφb' : φ b' ≠ 0 := fun h0 ↦ hb' ((hker b').mp h0)
  have hcross_L : ((a' * b : 𝓞 L) : L) = ((a * b' : 𝓞 L) : L) := by
    push_cast
    calc (a' : L) * (b : L) = (x * (b' : L)) * (b : L) := by rw [hxb']
      _ = (x * (b : L)) * (b' : L) := by ring
      _ = (a : L) * (b' : L) := by rw [hxb]
  have hcross : a' * b = a * b' := Subtype.val_injective hcross_L
  have hφ_cross : φ a' * φ b = φ a * φ b' := by
    rw [← map_mul, ← map_mul, hcross]
  exact (div_eq_div_iff hφb' hφb).mpr hφ_cross

/-- Construct a `DVRVal L k` from a height-one prime `w` of `𝓞 L` and a ring hom `φ : 𝓞 L →+* k`
    with kernel `w.asIdeal`. -/
noncomputable def dvrValOfHom (w : HeightOneSpectrum (𝓞 L)) (φ : 𝓞 L →+* k)
    (hker : ∀ a : 𝓞 L, φ a = 0 ↔ a ∈ w.asIdeal) : DVRVal L k where
  ord := ord_of_adicVal w
  ord_zero := by unfold ord_of_adicVal; rw [dif_pos rfl]
  ord_one := by
    unfold ord_of_adicVal
    rw [dif_neg one_ne_zero]
    have h1 : w.valuation L 1 = 1 := map_one _
    have h2 : WithZero.unzero ((Valuation.ne_zero_iff (w.valuation L)).mpr one_ne_zero) = 1 := by
      apply WithZero.coe_injective
      rw [WithZero.coe_unzero, h1]; rfl
    rw [h2]; simp
  ord_neg x := by
    by_cases hx : x = 0
    · simp [hx]
    · have hnx : -x ≠ 0 := neg_ne_zero.mpr hx
      have h1 : w.valuation L (-x) = w.valuation L x := Valuation.map_neg _ x
      rw [adicVal_eq_ofAdd w hnx, adicVal_eq_ofAdd w hx] at h1
      have h2 := Multiplicative.ofAdd.injective (WithZero.coe_injective h1)
      omega
  ord_mul {x y} hx hy := by
    have hxy : x * y ≠ 0 := mul_ne_zero hx hy
    have h1 : w.valuation L (x * y) = w.valuation L x * w.valuation L y := map_mul _ x y
    rw [adicVal_eq_ofAdd w hxy, adicVal_eq_ofAdd w hx, adicVal_eq_ofAdd w hy,
      ← WithZero.coe_mul, ← ofAdd_add] at h1
    have h2 := Multiplicative.ofAdd.injective (WithZero.coe_injective h1)
    omega
  ord_add_ge {x y} hx hy hxy := by
    have h1 : w.valuation L (x + y) ≤ max (w.valuation L x) (w.valuation L y) :=
      Valuation.map_add _ x y
    rw [adicVal_eq_ofAdd w hxy, adicVal_eq_ofAdd w hx, adicVal_eq_ofAdd w hy] at h1
    rcases le_total (w.valuation L x) (w.valuation L y) with hle | hle
    · rw [adicVal_eq_ofAdd w hx, adicVal_eq_ofAdd w hy] at hle
      have hle' : -ord_of_adicVal w x ≤ -ord_of_adicVal w y :=
        Multiplicative.ofAdd_le.mp (WithZero.coe_le_coe.mp hle)
      have hmax : max (WithZero.coe (Multiplicative.ofAdd (-ord_of_adicVal w x)))
          (WithZero.coe (Multiplicative.ofAdd (-ord_of_adicVal w y))) =
          WithZero.coe (Multiplicative.ofAdd (-ord_of_adicVal w y)) :=
        max_eq_right (WithZero.coe_le_coe.mpr (Multiplicative.ofAdd_le.mpr hle'))
      rw [hmax] at h1
      have h2 : -ord_of_adicVal w (x + y) ≤ -ord_of_adicVal w y :=
        Multiplicative.ofAdd_le.mp (WithZero.coe_le_coe.mp h1)
      omega
    · rw [adicVal_eq_ofAdd w hx, adicVal_eq_ofAdd w hy] at hle
      have hle' : -ord_of_adicVal w y ≤ -ord_of_adicVal w x :=
        Multiplicative.ofAdd_le.mp (WithZero.coe_le_coe.mp hle)
      have hmax : max (WithZero.coe (Multiplicative.ofAdd (-ord_of_adicVal w x)))
          (WithZero.coe (Multiplicative.ofAdd (-ord_of_adicVal w y))) =
          WithZero.coe (Multiplicative.ofAdd (-ord_of_adicVal w x)) :=
        max_eq_left (WithZero.coe_le_coe.mpr (Multiplicative.ofAdd_le.mpr hle'))
      rw [hmax] at h1
      have h2 : -ord_of_adicVal w (x + y) ≤ -ord_of_adicVal w x :=
        Multiplicative.ofAdd_le.mp (WithZero.coe_le_coe.mp h1)
      omega
  res := res_of_hom w φ
  res_zero := by
    have h1 : (1 : 𝓞 L) ∉ w.asIdeal := w.isPrime.ne_top ∘ (Ideal.eq_top_iff_one _).mpr
    rw [res_of_hom_eq_div w φ hker h1 (a := 0) (by simp)]
    simp
  res_one := by
    have h1 : (1 : 𝓞 L) ∉ w.asIdeal := w.isPrime.ne_top ∘ (Ideal.eq_top_iff_one _).mpr
    rw [res_of_hom_eq_div w φ hker h1 (a := 1) (by simp)]
    simp
  res_add {x y} hx hy := by
    obtain ⟨a₁, b₁, hb₁, h₁⟩ := (adicVal_le_one_iff_exists_frac w x).mp
      ((adicVal_le_one_iff_ord w x).mpr hx)
    obtain ⟨a₂, b₂, hb₂, h₂⟩ := (adicVal_le_one_iff_exists_frac w y).mp
      ((adicVal_le_one_iff_ord w y).mpr hy)
    have hb₁₂ : b₁ * b₂ ∉ w.asIdeal := fun hmem ↦
      (w.isPrime.mem_or_mem hmem).elim hb₁ hb₂
    have hsum : (x + y) * ((b₁ * b₂ : 𝓞 L) : L) = ((a₁ * b₂ + a₂ * b₁ : 𝓞 L) : L) := by
      push_cast
      calc (x + y) * ((b₁ : L) * (b₂ : L))
          = (x * (b₁ : L)) * (b₂ : L) + (y * (b₂ : L)) * (b₁ : L) := by ring
        _ = (a₁ : L) * (b₂ : L) + (a₂ : L) * (b₁ : L) := by rw [h₁, h₂]
    rw [res_of_hom_eq_div w φ hker hb₁ h₁, res_of_hom_eq_div w φ hker hb₂ h₂,
      res_of_hom_eq_div w φ hker hb₁₂ hsum]
    have hφb₁ : φ b₁ ≠ 0 := fun h0 ↦ hb₁ ((hker b₁).mp h0)
    have hφb₂ : φ b₂ ≠ 0 := fun h0 ↦ hb₂ ((hker b₂).mp h0)
    simp only [map_add, map_mul]
    field_simp [hφb₁, hφb₂]
  res_neg {x} hx := by
    obtain ⟨a, b, hb, h⟩ := (adicVal_le_one_iff_exists_frac w x).mp
      ((adicVal_le_one_iff_ord w x).mpr hx)
    have hneg : (-x) * (b : L) = ((-a : 𝓞 L) : L) := by
      push_cast; rw [neg_mul, h]
    rw [res_of_hom_eq_div w φ hker hb h, res_of_hom_eq_div w φ hker hb hneg, map_neg, neg_div]
  res_mul {x y} hx hy := by
    obtain ⟨a₁, b₁, hb₁, h₁⟩ := (adicVal_le_one_iff_exists_frac w x).mp
      ((adicVal_le_one_iff_ord w x).mpr hx)
    obtain ⟨a₂, b₂, hb₂, h₂⟩ := (adicVal_le_one_iff_exists_frac w y).mp
      ((adicVal_le_one_iff_ord w y).mpr hy)
    have hb₁₂ : b₁ * b₂ ∉ w.asIdeal := fun hmem ↦
      (w.isPrime.mem_or_mem hmem).elim hb₁ hb₂
    have hprod : (x * y) * ((b₁ * b₂ : 𝓞 L) : L) = ((a₁ * a₂ : 𝓞 L) : L) := by
      push_cast
      calc (x * y) * ((b₁ : L) * (b₂ : L))
          = (x * (b₁ : L)) * (y * (b₂ : L)) := by ring
        _ = (a₁ : L) * (a₂ : L) := by rw [h₁, h₂]
    rw [res_of_hom_eq_div w φ hker hb₁ h₁, res_of_hom_eq_div w φ hker hb₂ h₂,
      res_of_hom_eq_div w φ hker hb₁₂ hprod, map_mul, map_mul, div_mul_div_comm]
  res_eq_zero_iff {x} hx := by
    obtain ⟨a, b, hb, h⟩ := (adicVal_le_one_iff_exists_frac w x).mp
      ((adicVal_le_one_iff_ord w x).mpr hx)
    rw [res_of_hom_eq_div w φ hker hb h]
    have hφb : φ b ≠ 0 := fun h0 ↦ hb ((hker b).mp h0)
    rw [div_eq_zero_iff, or_iff_left hφb, hker a, ← adicVal_lt_one_iff_ord w x]
    have hb_val : w.valuation L (b : L) = 1 := by
      change w.valuation L (algebraMap (𝓞 L) L b) = 1
      rw [HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.intValuation_eq_one_iff]
      exact hb
    have hmul := congrArg (w.valuation L) h
    rw [map_mul, hb_val, mul_one] at hmul
    rw [hmul]
    exact (HeightOneSpectrum.valuation_lt_one_iff_mem w a).symm

lemma dvrValOfHom_leO_iff_exists (w : HeightOneSpectrum (𝓞 L)) (φ : 𝓞 L →+* k)
    (hker : ∀ a : 𝓞 L, φ a = 0 ↔ a ∈ w.asIdeal) (x : L) :
    (dvrValOfHom w φ hker).leO 0 x ↔ ∃ a b : 𝓞 L, b ∉ w.asIdeal ∧ x * (b : L) = (a : L) := by
  change (x = 0 ∨ 0 ≤ ord_of_adicVal w x) ↔ _
  rw [← adicVal_le_one_iff_ord, adicVal_le_one_iff_exists_frac]

lemma dvrValOfHom_res_eq_div (w : HeightOneSpectrum (𝓞 L)) (φ : 𝓞 L →+* k)
    (hker : ∀ a : 𝓞 L, φ a = 0 ↔ a ∈ w.asIdeal)
    {x : L} {a b : 𝓞 L} (hb : b ∉ w.asIdeal) (hxb : x * (b : L) = (a : L)) :
    (dvrValOfHom w φ hker).res x = φ a / φ b :=
  res_of_hom_eq_div w φ hker hb hxb

lemma dvrValOfHom_rat (w : HeightOneSpectrum (𝓞 L)) (φ : 𝓞 L →+* k)
    (hker : ∀ a : 𝓞 L, φ a = 0 ↔ a ∈ w.asIdeal)
    {p : ℕ} [Fact p.Prime] [CharP k p] {q : ℚ} (hq : ¬ p ∣ q.den) :
    (dvrValOfHom w φ hker).leO 0 (algebraMap ℚ L q) ∧
    (dvrValOfHom w φ hker).res (algebraMap ℚ L q) = (q.num : k) * ((q.den : k))⁻¹ := by
  have hden_ne_k : (q.den : k) ≠ 0 := by
    intro h0; exact hq ((CharP.cast_eq_zero_iff k p q.den).mp h0)
  have hden_not_mem : (q.den : 𝓞 L) ∉ w.asIdeal := by
    intro hmem
    have h0 := (hker (q.den : 𝓞 L)).mpr hmem
    rw [map_natCast] at h0
    exact hden_ne_k h0
  have hmul : algebraMap ℚ L q * ((q.den : 𝓞 L) : L) = ((q.num : 𝓞 L) : L) := by
    have hq_eq : q * (q.den : ℚ) = (q.num : ℚ) := Rat.mul_den_eq_num q
    have hmap := congrArg (algebraMap ℚ L) hq_eq
    rw [map_mul, map_natCast, map_intCast] at hmap
    change algebraMap ℚ L q * algebraMap (𝓞 L) L (q.den : 𝓞 L) = algebraMap (𝓞 L) L (q.num : 𝓞 L)
    rw [map_natCast, map_intCast]
    exact hmap
  refine ⟨(dvrValOfHom_leO_iff_exists w φ hker _).mpr ⟨(q.num : 𝓞 L), (q.den : 𝓞 L), hden_not_mem, hmul⟩, ?_⟩
  rw [dvrValOfHom_res_eq_div w φ hker hden_not_mem hmul, map_intCast, map_natCast, div_eq_mul_inv]

lemma dvrValOfHom_frob (w : HeightOneSpectrum (𝓞 L)) (φ : 𝓞 L →+* k)
    (hker : ∀ a : 𝓞 L, φ a = 0 ↔ a ∈ w.asIdeal)
    {p : ℕ} (hp : p.Prime)
    (σL : L ≃ₐ[ℚ] L)
    (hσ_frob : ∀ a : 𝓞 L, φ ⟨σL a.1, a.2.map σL.toAlgHom⟩ = (φ a) ^ p) :
    (∀ x : L, (dvrValOfHom w φ hker).leO 0 x ↔ (dvrValOfHom w φ hker).leO 0 (σL x)) ∧
    (∀ x : L, (dvrValOfHom w φ hker).leO 0 x →
      (dvrValOfHom w φ hker).res (σL x) = ((dvrValOfHom w φ hker).res x) ^ p) := by
  have hσ_mem : ∀ a : 𝓞 L, a ∈ w.asIdeal ↔ (⟨σL a.1, a.2.map σL.toAlgHom⟩ : 𝓞 L) ∈ w.asIdeal := by
    intro a
    let a' : 𝓞 L := ⟨σL a.1, a.2.map σL.toAlgHom⟩
    change a ∈ w.asIdeal ↔ a' ∈ w.asIdeal
    rw [← hker a, ← hker a', hσ_frob a]
    exact ⟨fun h ↦ by rw [h, zero_pow hp.ne_zero], fun h ↦ eq_zero_of_pow_eq_zero h⟩
  have hσ_inv_mem : ∀ a : 𝓞 L,
      a ∈ w.asIdeal ↔ (⟨σL.symm a.1, a.2.map σL.symm.toAlgHom⟩ : 𝓞 L) ∈ w.asIdeal := by
    intro a
    let a' : 𝓞 L := ⟨σL.symm a.1, a.2.map σL.symm.toAlgHom⟩
    have h1 := hσ_mem a'
    have h2 : (⟨σL a'.1, a'.2.map σL.toAlgHom⟩ : 𝓞 L) = a := by
      apply Subtype.ext; exact σL.apply_symm_apply a.1
    rw [h2] at h1
    exact h1.symm
  constructor
  · intro x
    rw [dvrValOfHom_leO_iff_exists, dvrValOfHom_leO_iff_exists]
    constructor
    · rintro ⟨a, b, hb, hxb⟩
      let a' : 𝓞 L := ⟨σL a.1, a.2.map σL.toAlgHom⟩
      let b' : 𝓞 L := ⟨σL b.1, b.2.map σL.toAlgHom⟩
      refine ⟨a', b', fun h ↦ hb ((hσ_mem b).mpr h), ?_⟩
      change σL x * σL b.1 = σL a.1
      have hxb0 : x * b.1 = a.1 := hxb
      rw [← map_mul, hxb0]
    · rintro ⟨a, b, hb, hxb⟩
      let a' : 𝓞 L := ⟨σL.symm a.1, a.2.map σL.symm.toAlgHom⟩
      let b' : 𝓞 L := ⟨σL.symm b.1, b.2.map σL.symm.toAlgHom⟩
      refine ⟨a', b', fun h ↦ hb ((hσ_inv_mem b).mpr h), ?_⟩
      change x * σL.symm b.1 = σL.symm a.1
      apply σL.injective
      rw [map_mul, σL.apply_symm_apply, σL.apply_symm_apply]
      exact hxb
  · intro x hx
    obtain ⟨a, b, hb, hxb⟩ := (dvrValOfHom_leO_iff_exists w φ hker x).mp hx
    let a' : 𝓞 L := ⟨σL a.1, a.2.map σL.toAlgHom⟩
    let b' : 𝓞 L := ⟨σL b.1, b.2.map σL.toAlgHom⟩
    have hb' : b' ∉ w.asIdeal := fun h ↦ hb ((hσ_mem b).mpr h)
    have hxb' : σL x * (b' : L) = (a' : L) := by
      change σL x * σL b.1 = σL a.1
      have hxb0 : x * b.1 = a.1 := hxb
      rw [← map_mul, hxb0]
    rw [dvrValOfHom_res_eq_div w φ hker hb hxb, dvrValOfHom_res_eq_div w φ hker hb' hxb',
      hσ_frob a, hσ_frob b, div_pow]

end NumberFieldDVR

section TorsionTransfer

private lemma exists_resHom_to_algClosure {L : Type*} [Field L] [NumberField L]
    {p : ℕ} [hpFact : Fact p.Prime]
    (P : Ideal (𝓞 L)) (hP_max : P.IsMaximal) (hP_lies : P.LiesOver (Ideal.span {(p : ℤ)}))
    (σL : L ≃ₐ[ℚ] L)
    (hfrob_mk : ∀ a : 𝓞 L, Ideal.Quotient.mk P ⟨σL a.1, a.2.map σL.toAlgHom⟩ =
      (Ideal.Quotient.mk P a) ^ p) :
    ∃ (w : HeightOneSpectrum (𝓞 L)) (φ : 𝓞 L →+* AlgebraicClosure (ZMod p)),
      w.asIdeal = P ∧
      (∀ a : 𝓞 L, φ a = 0 ↔ a ∈ w.asIdeal) ∧
      (∀ a : 𝓞 L, φ ⟨σL a.1, a.2.map σL.toAlgHom⟩ = (φ a) ^ p) := by
  have hp : p.Prime := hpFact.out
  have hp_in_P : ((p : ℤ) : 𝓞 L) ∈ P := by
    have h1 : (p : ℤ) ∈ Ideal.span {(p : ℤ)} := Ideal.subset_span rfl
    rw [hP_lies.over] at h1
    exact h1
  have hP_ne_bot : P ≠ ⊥ := by
    intro hbot
    rw [hbot, Ideal.mem_bot] at hp_in_P
    have h0 : (p : ℤ) = 0 := Int.cast_eq_zero.mp hp_in_P
    exact hp.ne_zero (Int.natCast_eq_zero.mp h0)
  let w : HeightOneSpectrum (𝓞 L) := ⟨P, hP_max.isPrime, hP_ne_bot⟩
  let _ : Field (𝓞 L ⧸ P) := Ideal.Quotient.field P
  have hp_zero_kP : ((p : ℕ) : 𝓞 L ⧸ P) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk P), Ideal.Quotient.eq_zero_iff_mem]
    exact_mod_cast hp_in_P
  have _ : CharP (𝓞 L ⧸ P) p := by
    constructor
    intro n
    constructor
    · intro hn
      by_contra hndvd
      have hcop : Nat.Coprime p n := hp.coprime_iff_not_dvd.mpr hndvd
      have hab := Nat.gcd_eq_gcd_ab p n
      have h1 : (1 : 𝓞 L ⧸ P) = 0 := by
        have h := congrArg (Int.cast (R := 𝓞 L ⧸ P)) hab
        simp only [hcop.gcd_eq_one, Nat.cast_one, Int.cast_one, Int.cast_add, Int.cast_mul,
          Int.cast_natCast, hp_zero_kP, hn, zero_mul, add_zero] at h
        exact h
      exact one_ne_zero h1
    · rintro ⟨m, rfl⟩; rw [Nat.cast_mul, hp_zero_kP, zero_mul]
  let pZ : Ideal ℤ := Ideal.span {(p : ℤ)}
  have _ : Finite (𝓞 L ⧸ P) := by
    have hfin_Z : Module.Finite ℤ (𝓞 L ⧸ P) :=
      Module.Finite.of_surjective (Ideal.Quotient.mkₐ ℤ P).toLinearMap Ideal.Quotient.mk_surjective
    have hfin_mod : Module.Finite (ℤ ⧸ pZ) (𝓞 L ⧸ P) :=
      Module.Finite.of_restrictScalars_finite ℤ (ℤ ⧸ pZ) (𝓞 L ⧸ P)
    have hkp_fin : Finite (ℤ ⧸ pZ) := by
      let e : ℤ ⧸ pZ ≃+* ZMod p := Int.quotientSpanNatEquivZMod p
      exact Finite.of_equiv (ZMod p) e.toEquiv.symm
    exact Module.finite_of_finite (ℤ ⧸ pZ)
  let _ : Algebra (ZMod p) (𝓞 L ⧸ P) := (ZMod.castHom (dvd_refl p) (𝓞 L ⧸ P)).toAlgebra
  have _ : Algebra.IsAlgebraic (ZMod p) (𝓞 L ⧸ P) := by
    have _ : FiniteDimensional (ZMod p) (𝓞 L ⧸ P) := Module.Finite.of_finite
    exact Algebra.IsAlgebraic.of_finite (ZMod p) (𝓞 L ⧸ P)
  let ι : (𝓞 L ⧸ P) →ₐ[ZMod p] AlgebraicClosure (ZMod p) := IsAlgClosed.lift
  let φ : 𝓞 L →+* AlgebraicClosure (ZMod p) := ι.toRingHom.comp (Ideal.Quotient.mk P)
  refine ⟨w, φ, rfl, ?_, ?_⟩
  · intro a
    change ι (Ideal.Quotient.mk P a) = 0 ↔ a ∈ P
    rw [map_eq_zero_iff ι ι.toRingHom.injective, Ideal.Quotient.eq_zero_iff_mem]
  · intro a
    change ι (Ideal.Quotient.mk P ⟨σL a.1, a.2.map σL.toAlgHom⟩) = (ι (Ideal.Quotient.mk P a)) ^ p
    rw [hfrob_mk a, map_pow]

private lemma redCurve_eq_reduceCurveModP (L : IntermediateField ℚ (AlgebraicClosure ℚ))
    [hfd : FiniteDimensional ℚ L]
    {p : ℕ} [Fact p.Prime]
    (w : HeightOneSpectrum (𝓞 L)) (φ : 𝓞 L →+* AlgebraicClosure (ZMod p))
    (hker : ∀ a : 𝓞 L, φ a = 0 ↔ a ∈ w.asIdeal)
    (W : WeierstrassCurve.Affine ℚ)
    (ha₁ : W.a₁ = 0) (ha₂ : W.a₂ = 0) (ha₃ : W.a₃ = 0)
    (ha₄ : ¬ p ∣ W.a₄.den) (ha₆ : ¬ p ∣ W.a₆.den) :
    have _ : NumberField L := { to_finiteDimensional := hfd }
    redCurve (dvrValOfHom w φ hker) (W.baseChange L) =
      (reduceCurveModP (W : WeierstrassCurve ℚ) p).toAffine.baseChange (AlgebraicClosure (ZMod p)) := by
  have _ : NumberField L := { to_finiteDimensional := hfd }
  let v := dvrValOfHom w φ hker
  have h0 : ratModP p 0 = 0 := by simp [ratModP]
  have hrat : ∀ q : ℚ, ¬ p ∣ q.den →
      v.res (algebraMap ℚ L q) = algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) (ratModP p q) := by
    intro q hq
    have hq_eq : algebraMap ℚ L q = (q : L) := map_ratCast (algebraMap ℚ L) q
    have hq_eq2 : (q : L) = @algebraMap ℚ L _ _ DivisionRing.toRatAlgebra q := by
      exact (map_ratCast (@algebraMap ℚ L _ _ DivisionRing.toRatAlgebra) q).symm
    rw [hq_eq, hq_eq2, (dvrValOfHom_rat w φ hker hq).2]
    unfold ratModP
    simp only [map_mul, map_inv₀, map_intCast, map_natCast]
  have h1 : (0 : AlgebraicClosure (ZMod p)) = algebraMap (ZMod p) _ (ratModP p W.a₁) := by
    rw [ha₁, h0, map_zero]
  have h2 : (0 : AlgebraicClosure (ZMod p)) = algebraMap (ZMod p) _ (ratModP p W.a₂) := by
    rw [ha₂, h0, map_zero]
  have h3 : (0 : AlgebraicClosure (ZMod p)) = algebraMap (ZMod p) _ (ratModP p W.a₃) := by
    rw [ha₃, h0, map_zero]
  have h4 := hrat W.a₄ ha₄
  have h6 := hrat W.a₆ ha₆
  change (WeierstrassCurve.mk 0 0 0 (v.res (algebraMap ℚ L W.a₄)) (v.res (algebraMap ℚ L W.a₆)) :
        WeierstrassCurve (AlgebraicClosure (ZMod p))) =
    WeierstrassCurve.mk (algebraMap (ZMod p) _ (ratModP p W.a₁))
      (algebraMap (ZMod p) _ (ratModP p W.a₂)) (algebraMap (ZMod p) _ (ratModP p W.a₃))
      (algebraMap (ZMod p) _ (ratModP p W.a₄)) (algebraMap (ZMod p) _ (ratModP p W.a₆))
  exact congr (congr (congr (congr (congrArg WeierstrassCurve.mk h1) h2) h3) h4) h6

private lemma liftPointToSubfield {W : WeierstrassCurve.Affine ℚ}
    (L : IntermediateField ℚ (AlgebraicClosure ℚ))
    (P : (W.baseChange (AlgebraicClosure ℚ)).Point)
    (hmem : ∀ x y h, P = Affine.Point.some x y h → x ∈ L ∧ y ∈ L) :
    ∃ PL : (W.baseChange L).Point,
      Affine.Point.map (W' := W) L.val PL = P := by
  cases P with
  | zero => exact ⟨0, map_zero _⟩
  | some x y h =>
    obtain ⟨hx, hy⟩ := hmem x y h rfl
    have hns : (W.baseChange L).Nonsingular ⟨x, hx⟩ ⟨y, hy⟩ :=
      (W.baseChange_nonsingular L.val.injective ⟨x, hx⟩ ⟨y, hy⟩).mp h
    exact ⟨Affine.Point.some ⟨x, hx⟩ ⟨y, hy⟩ hns, rfl⟩

private lemma map_val_injective {W : WeierstrassCurve.Affine ℚ}
    (L : IntermediateField ℚ (AlgebraicClosure ℚ)) :
    Function.Injective (Affine.Point.map (W' := W) L.val) := by
  intro P₁ P₂ h
  cases P₁ with
  | zero =>
    cases P₂ with
    | zero => rfl
    | some x₂ y₂ h₂ =>
      change Affine.Point.zero = Affine.Point.some _ _ _ at h
      cases h
  | some x₁ y₁ h₁ =>
    cases P₂ with
    | zero =>
      change Affine.Point.some _ _ _ = Affine.Point.zero at h
      cases h
    | some x₂ y₂ h₂ =>
      change Affine.Point.some (L.val x₁) (L.val y₁) _ =
        Affine.Point.some (L.val x₂) (L.val y₂) _ at h
      injection h with hx hy
      have hx' : x₁ = x₂ := L.val.injective hx
      have hy' : y₁ = y₂ := L.val.injective hy
      subst hx'; subst hy'; rfl

private lemma point_map_comm_frob {W : WeierstrassCurve.Affine ℚ}
    (L : IntermediateField ℚ (AlgebraicClosure ℚ))
    (σL : L ≃ₐ[ℚ] L) (σ : Field.absoluteGaloisGroup ℚ)
    (hσ_agree : ∀ x : L, σ.toAlgHom x.1 = (σL x).1)
    (PL : (W.baseChange L).Point) :
    Affine.Point.map (W' := W) L.val (Affine.Point.map (W' := W) σL.toAlgHom PL) =
      Affine.Point.map (W' := W) σ.toAlgHom (Affine.Point.map (W' := W) L.val PL) := by
  cases PL with
  | zero => rfl
  | some x y h =>
    change Affine.Point.some (L.val (σL x)) (L.val (σL y)) _ =
      Affine.Point.some (σ.toAlgHom (L.val x)) (σ.toAlgHom (L.val y)) _
    have hx : L.val (σL x) = σ.toAlgHom (L.val x) := (hσ_agree x).symm
    have hy : L.val (σL y) = σ.toAlgHom (L.val y) := (hσ_agree y).symm
    congr 1

private def addMonoidHom_change_decEq {F G : Type*} [Field F] [AddZeroClass G]
    (W : WeierstrassCurve.Affine F) (d₁ d₂ : DecidableEq F)
    (f : @AddMonoidHom W.Point G
      (@AddZeroClass.toAddZero _ (@Affine.Point.instAddZeroClass F _ W d₁)) _) :
    @AddMonoidHom W.Point G
      (@AddZeroClass.toAddZero _ (@Affine.Point.instAddZeroClass F _ W d₂)) _ where
  toFun := f
  map_zero' := f.map_zero'
  map_add' P Q := by cases Subsingleton.elim d₁ d₂; exact f.map_add' P Q

private lemma nsmul_change_decEq {F : Type*} [Field F]
    (W : WeierstrassCurve.Affine F) (d₁ d₂ : DecidableEq F) (n : ℕ) (P : W.Point) :
    @HSMul.hSMul ℕ W.Point W.Point (@instHSMul ℕ W.Point (@NSMul.toSMul W.Point
      (@AddMonoid.toNSMul W.Point (@SubNegMonoid.toAddMonoid W.Point
        (@AddGroup.toSubNegMonoid W.Point (@AddCommGroup.toAddGroup W.Point
          (@Affine.Point.instAddCommGroup F _ W d₁))))))) n P =
    @HSMul.hSMul ℕ W.Point W.Point (@instHSMul ℕ W.Point (@NSMul.toSMul W.Point
      (@AddMonoid.toNSMul W.Point (@SubNegMonoid.toAddMonoid W.Point
        (@AddGroup.toSubNegMonoid W.Point (@AddCommGroup.toAddGroup W.Point
          (@Affine.Point.instAddCommGroup F _ W d₂))))))) n P := by
  cases Subsingleton.elim d₁ d₂; rfl

private lemma redToModP_frob (L : IntermediateField ℚ (AlgebraicClosure ℚ))
    [hfd : FiniteDimensional ℚ L]
    {p : ℕ} [hpFact : Fact p.Prime]
    (w : HeightOneSpectrum (𝓞 L)) (φ : 𝓞 L →+* AlgebraicClosure (ZMod p))
    (hker : ∀ a : 𝓞 L, φ a = 0 ↔ a ∈ w.asIdeal)
    (σL : L ≃ₐ[ℚ] L)
    (hσ_frob : ∀ a : 𝓞 L, φ ⟨σL a.1, a.2.map σL.toAlgHom⟩ = (φ a) ^ p)
    (W : WeierstrassCurve.Affine ℚ)
    (ha₁ : W.a₁ = 0) (ha₂ : W.a₂ = 0) (ha₃ : W.a₃ = 0)
    (ha₄ : ¬ p ∣ W.a₄.den) (ha₆ : ¬ p ∣ W.a₆.den)
    (hEll_red : (reduceCurveModP (W : WeierstrassCurve ℚ) p).IsElliptic)
    (h2k : (2 : AlgebraicClosure (ZMod p)) ≠ 0) :
    ∃ red : (W.baseChange L).Point →+
        ((reduceCurveModP (W : WeierstrassCurve ℚ) p).toAffine.baseChange
          (AlgebraicClosure (ZMod p))).Point,
      (∀ P : (W.baseChange L).Point,
        red (Affine.Point.map (W' := W) σL.toAlgHom P) =
          frobPtHom (reduceCurveModP (W : WeierstrassCurve ℚ) p) (red P)) ∧
      (∀ P : (W.baseChange L).Point, (5 : AlgebraicClosure (ZMod p)) ≠ 0 →
        5 • P = 0 → red P = 0 → P = 0) := by
  have _ : NumberField L := { to_finiteDimensional := hfd }
  have hp : p.Prime := hpFact.out
  let Ωp := AlgebraicClosure (ZMod p)
  let v := dvrValOfHom w φ hker
  have hW_eq : redCurve v (W.baseChange L) =
      (reduceCurveModP (W : WeierstrassCurve ℚ) p).toAffine.baseChange Ωp :=
    redCurve_eq_reduceCurveModP L w φ hker W ha₁ ha₂ ha₃ ha₄ ha₆
  have hEll_base : ((reduceCurveModP (W : WeierstrassCurve ℚ) p).toAffine.baseChange Ωp).IsElliptic := by
    change ((reduceCurveModP (W : WeierstrassCurve ℚ) p).map (algebraMap (ZMod p) Ωp)).IsElliptic
    rw [WeierstrassCurve.isElliptic_iff, WeierstrassCurve.map_Δ]
    exact ((WeierstrassCurve.isElliptic_iff _).mp hEll_red).map _
  have hEll_rc : (redCurve v (W.baseChange L)).IsElliptic := hW_eq.symm ▸ hEll_base
  have ha₁L : (W.baseChange L).a₁ = 0 := by change algebraMap ℚ L W.a₁ = 0; rw [ha₁, map_zero]
  have ha₂L : (W.baseChange L).a₂ = 0 := by change algebraMap ℚ L W.a₂ = 0; rw [ha₂, map_zero]
  have ha₃L : (W.baseChange L).a₃ = 0 := by change algebraMap ℚ L W.a₃ = 0; rw [ha₃, map_zero]
  have hrat_eq : ∀ q : ℚ, algebraMap ℚ L q = @algebraMap ℚ L _ _ DivisionRing.toRatAlgebra q := fun q ↦
    (map_ratCast (algebraMap ℚ L) q).trans
      (map_ratCast (@algebraMap ℚ L _ _ DivisionRing.toRatAlgebra) q).symm
  have hA_int : v.leO 0 (W.baseChange L).a₄ := by
    change v.leO 0 (algebraMap ℚ L W.a₄)
    rw [hrat_eq]; exact (dvrValOfHom_rat w φ hker ha₄).1
  have hB_int : v.leO 0 (W.baseChange L).a₆ := by
    change v.leO 0 (algebraMap ℚ L W.a₆)
    rw [hrat_eq]; exact (dvrValOfHom_rat w φ hker ha₆).1
  let red0 := redPtHom v (W.baseChange L) ha₁L ha₂L ha₃L hA_int hB_int hEll_rc h2k
  let eCast := addEquivCast hW_eq
  let red1 := addMonoidHom_change_decEq (W.baseChange L) (Classical.decEq L) inferInstance red0
  let red : (W.baseChange L).Point →+
      ((reduceCurveModP (W : WeierstrassCurve ℚ) p).toAffine.baseChange Ωp).Point :=
    eCast.toAddMonoidHom.comp red1
  let σL_rat : @AlgEquiv ℚ L L _ _ _ DivisionRing.toRatAlgebra DivisionRing.toRatAlgebra :=
    { σL.toRingEquiv with
      commutes' := fun q ↦ by
        change σL (@algebraMap ℚ L _ _ DivisionRing.toRatAlgebra q) = _
        rw [← hrat_eq]; exact σL.commutes q }
  obtain ⟨hfrob_leO, hfrob_res⟩ := dvrValOfHom_frob w φ hker hp σL_rat hσ_frob
  refine ⟨red, ?_, ?_⟩
  · intro P
    cases P with
    | zero =>
      change red (Affine.Point.map (W' := W) σL.toAlgHom 0) =
        frobPtHom (reduceCurveModP (W : WeierstrassCurve ℚ) p) (red 0)
      rw [map_zero, map_zero, map_zero]
    | some x y h =>
      have hnsσ : (W.baseChange L).Nonsingular (σL x) (σL y) :=
        (W.baseChange_nonsingular σL.toAlgHom.injective x y).mpr h
      change eCast (redPtFun v (W.baseChange L) ha₁L ha₂L ha₃L hA_int hB_int hEll_rc
          (Affine.Point.some (σL x) (σL y) hnsσ)) =
        frobPtHom (reduceCurveModP (W : WeierstrassCurve ℚ) p)
          (eCast (redPtFun v (W.baseChange L) ha₁L ha₂L ha₃L hA_int hB_int hEll_rc
            (Affine.Point.some x y h)))
      dsimp only [redPtFun]
      by_cases hint : v.leO 0 x ∧ v.leO 0 y
      · have hintσ : v.leO 0 (σL x) ∧ v.leO 0 (σL y) :=
          ⟨(hfrob_leO x).mp hint.1, (hfrob_leO y).mp hint.2⟩
        rw [dif_pos hintσ, dif_pos hint]
        rw [addEquivCast_some hW_eq, addEquivCast_some hW_eq]
        change Affine.Point.some (v.res (σL x)) (v.res (σL y)) _ =
          Affine.Point.some (frobAlgHom p (v.res x)) (frobAlgHom p (v.res y)) _
        have hx' : v.res (σL x) = frobAlgHom p (v.res x) := hfrob_res x hint.1
        have hy' : v.res (σL y) = frobAlgHom p (v.res y) := hfrob_res y hint.2
        congr 1
      · have hintσ : ¬(v.leO 0 (σL x) ∧ v.leO 0 (σL y)) := fun ⟨h1, h2⟩ ↦
          hint ⟨(hfrob_leO x).mpr h1, (hfrob_leO y).mpr h2⟩
        rw [dif_neg hintσ, dif_neg hint, map_zero, map_zero]
  · intro P h5k h5P hred0
    have hred0' : red0 P = 0 := eCast.injective (by simpa [red, red1, addMonoidHom_change_decEq] using hred0)
    have h5P' := (nsmul_change_decEq (W.baseChange L) inferInstance (Classical.decEq L) 5 P).symm.trans h5P
    exact redPtHom_inj_fiveTorsion v (W.baseChange L) ha₁L ha₂L ha₃L hA_int hB_int hEll_rc
      h2k h5k P h5P' hred0'

/-- Main 5-torsion Frobenius transfer theorem:
    Given short Weierstrass elliptic curves `E, E'` over `ℚ` with a `G_ℚ`-equivariant isomorphism
    `E[5] ≃+ E'[5]`, and any good prime `p ≥ 7`, there exist reduced points `y₀ ∈ E_p(Ω_p)` and
    `y₀' ∈ E'_p(Ω_p)` with `y₀' ≠ 0`, `5 • y₀' = 0`, such that any Frobenius quadratic relation
    satisfied by `y₀` is also satisfied by `y₀'`. -/
theorem torsion_frob_transfer
    (E E' : WeierstrassCurve.Affine ℚ) [E.IsElliptic] [E'.IsElliptic]
    (hEa₁ : E.a₁ = 0) (hEa₂ : E.a₂ = 0) (hEa₃ : E.a₃ = 0)
    (hE'a₁ : E'.a₁ = 0) (hE'a₂ : E'.a₂ = 0) (hE'a₃ : E'.a₃ = 0)
    (e : (nsmulAddMonoidHom (α := E.galoisRepresentation.V) 5).ker ≃+
         (nsmulAddMonoidHom (α := E'.galoisRepresentation.V) 5).ker)
    (he : ∀ (σ : Field.absoluteGaloisGroup ℚ)
        (x y : (nsmulAddMonoidHom (α := E.galoisRepresentation.V) 5).ker),
        (y : E.galoisRepresentation.V) = E.galoisRepresentation.ρ σ x →
        (e y : E'.galoisRepresentation.V) = E'.galoisRepresentation.ρ σ (e x))
    {p : ℕ} [hpFact : Fact p.Prime] (hp2 : p ≠ 2) (hp5 : p ≠ 5)
    (hEa₄ : ¬ p ∣ E.a₄.den) (hEa₆ : ¬ p ∣ E.a₆.den)
    (hE'a₄ : ¬ p ∣ E'.a₄.den) (hE'a₆ : ¬ p ∣ E'.a₆.den)
    (hEllE : (reduceCurveModP (E : WeierstrassCurve ℚ) p).IsElliptic)
    (hEllE' : (reduceCurveModP (E' : WeierstrassCurve ℚ) p).IsElliptic) :
    ∃ (y₀ : ((reduceCurveModP (E : WeierstrassCurve ℚ) p).toAffine.baseChange
          (AlgebraicClosure (ZMod p))).Point)
      (y₀' : ((reduceCurveModP (E' : WeierstrassCurve ℚ) p).toAffine.baseChange
          (AlgebraicClosure (ZMod p))).Point),
      y₀' ≠ 0 ∧ 5 • y₀' = 0 ∧
      ∀ a : ℤ,
        frobPtHom (reduceCurveModP (E : WeierstrassCurve ℚ) p)
            (frobPtHom (reduceCurveModP (E : WeierstrassCurve ℚ) p) y₀) -
          a • frobPtHom (reduceCurveModP (E : WeierstrassCurve ℚ) p) y₀ +
          (p : ℤ) • y₀ = 0 →
        frobPtHom (reduceCurveModP (E' : WeierstrassCurve ℚ) p)
            (frobPtHom (reduceCurveModP (E' : WeierstrassCurve ℚ) p) y₀') -
          a • frobPtHom (reduceCurveModP (E' : WeierstrassCurve ℚ) p) y₀' +
          (p : ℤ) • y₀' = 0 := by
  have hp : p.Prime := hpFact.out
  let Ω := AlgebraicClosure ℚ
  let Ωp := AlgebraicClosure (ZMod p)
  have h2k : (2 : Ωp) ≠ 0 := by
    intro h0
    have hdvd : p ∣ 2 := (CharP.cast_eq_zero_iff Ωp p 2).mp h0
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hdvd)
  have h5k : (5 : Ωp) ≠ 0 := by
    intro h0
    have hdvd : p ∣ 5 := (CharP.cast_eq_zero_iff Ωp p 5).mp h0
    exact hp5 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_five).mp hdvd)
  have _ : (E.baseChange Ω).IsElliptic := by
    change ((E : WeierstrassCurve ℚ).map (algebraMap ℚ Ω)).IsElliptic
    rw [WeierstrassCurve.isElliptic_iff, WeierstrassCurve.map_Δ]
    exact E.isUnit_Δ.map _
  have _ : (E'.baseChange Ω).IsElliptic := by
    change ((E' : WeierstrassCurve ℚ).map (algebraMap ℚ Ω)).IsElliptic
    rw [WeierstrassCurve.isElliptic_iff, WeierstrassCurve.map_Δ]
    exact E'.isUnit_Δ.map _
  have hEΩ_a₁ : (E.baseChange Ω).a₁ = 0 := by change algebraMap ℚ Ω E.a₁ = 0; rw [hEa₁, map_zero]
  have hEΩ_a₂ : (E.baseChange Ω).a₂ = 0 := by change algebraMap ℚ Ω E.a₂ = 0; rw [hEa₂, map_zero]
  have hEΩ_a₃ : (E.baseChange Ω).a₃ = 0 := by change algebraMap ℚ Ω E.a₃ = 0; rw [hEa₃, map_zero]
  have hE'Ω_a₁ : (E'.baseChange Ω).a₁ = 0 := by change algebraMap ℚ Ω E'.a₁ = 0; rw [hE'a₁, map_zero]
  have hE'Ω_a₂ : (E'.baseChange Ω).a₂ = 0 := by change algebraMap ℚ Ω E'.a₂ = 0; rw [hE'a₂, map_zero]
  have hE'Ω_a₃ : (E'.baseChange Ω).a₃ = 0 := by change algebraMap ℚ Ω E'.a₃ = 0; rw [hE'a₃, map_zero]
  obtain ⟨hfinE, x₀_pt, hx₀_ne, hx₀_5⟩ :=
    short_fiveTorsion_finite_and_nontrivial (E.baseChange Ω) hEΩ_a₁ hEΩ_a₂ hEΩ_a₃
  obtain ⟨hfinE', -, -, -⟩ :=
    short_fiveTorsion_finite_and_nontrivial (E'.baseChange Ω) hE'Ω_a₁ hE'Ω_a₂ hE'Ω_a₃
  let coordsOf : ∀ {W : WeierstrassCurve.Affine Ω}, W.Point → Set Ω
    | _, .zero => ∅
    | _, .some x y _ => {x, y}
  have hcoords_fin : ∀ {W : WeierstrassCurve.Affine Ω} (P : W.Point), (coordsOf P).Finite := by
    intro W P
    cases P with
    | zero => exact Set.finite_empty
    | some x y _ => exact (Set.finite_singleton y).insert x
  let T5E := {P : (E.baseChange Ω).Point // 5 • P = 0}
  let T5E' := {P : (E'.baseChange Ω).Point // 5 • P = 0}
  have _ : Finite T5E := hfinE
  have _ : Finite T5E' := hfinE'
  let S : Set Ω := (⋃ P : T5E, coordsOf P.1) ∪ (⋃ P : T5E', coordsOf P.1)
  have hS_fin : S.Finite :=
    (Set.finite_iUnion fun P : T5E ↦ hcoords_fin P.1).union
      (Set.finite_iUnion fun P : T5E' ↦ hcoords_fin P.1)
  obtain ⟨L, hL_fd, _, P, hP_max, hP_lies, σL, σ, hS_sub, hσ_agree, _, _, hfrob_mk⟩ :=
    exists_splittingField_and_frob S hS_fin hp
  have _ : NumberField L := { to_finiteDimensional := hL_fd }
  obtain ⟨w, φ, _, hker, hσ_frob⟩ :=
    exists_resHom_to_algClosure P hP_max hP_lies σL hfrob_mk
  obtain ⟨redE, hredE_frob, hredE_inj⟩ :=
    redToModP_frob L w φ hker σL hσ_frob E hEa₁ hEa₂ hEa₃ hEa₄ hEa₆ hEllE h2k
  obtain ⟨redE', hredE'_frob, hredE'_inj⟩ :=
    redToModP_frob L w φ hker σL hσ_frob E' hE'a₁ hE'a₂ hE'a₃ hE'a₄ hE'a₆ hEllE' h2k
  let x₀ : (nsmulAddMonoidHom (α := E.galoisRepresentation.V) 5).ker := ⟨x₀_pt, hx₀_5⟩
  have hx₀_ne0 : x₀ ≠ 0 := fun h0 ↦ hx₀_ne (congrArg Subtype.val h0)
  have hex₀_ne0 : (e x₀ : E'.galoisRepresentation.V) ≠ 0 := by
    intro h0
    have h1 : e x₀ = 0 := Subtype.ext h0
    exact hx₀_ne0 (e.injective (h1.trans (map_zero e).symm))
  obtain ⟨x₀_L, hx₀_L⟩ := liftPointToSubfield (W := E) L x₀.1 (by
    intro x y h hEq
    have hxS : x ∈ S := Set.mem_union_left _ (Set.mem_iUnion.mpr ⟨⟨x₀.1, hx₀_5⟩, by
      show x ∈ coordsOf x₀.1; rw [hEq]; simp [coordsOf]⟩)
    have hyS : y ∈ S := Set.mem_union_left _ (Set.mem_iUnion.mpr ⟨⟨x₀.1, hx₀_5⟩, by
      show y ∈ coordsOf x₀.1; rw [hEq]; simp [coordsOf]⟩)
    exact ⟨hS_sub hxS, hS_sub hyS⟩)
  obtain ⟨x₀'_L, hx₀'_L⟩ := liftPointToSubfield (W := E') L (e x₀).1 (by
    intro x y h hEq
    have hxS : x ∈ S := Set.mem_union_right _ (Set.mem_iUnion.mpr ⟨⟨(e x₀).1, (e x₀).2⟩, by
      show x ∈ coordsOf (e x₀).1; rw [hEq]; simp [coordsOf]⟩)
    have hyS : y ∈ S := Set.mem_union_right _ (Set.mem_iUnion.mpr ⟨⟨(e x₀).1, (e x₀).2⟩, by
      show y ∈ coordsOf (e x₀).1; rw [hEq]; simp [coordsOf]⟩)
    exact ⟨hS_sub hxS, hS_sub hyS⟩)
  have hx₀_L_5 : 5 • x₀_L = 0 := map_val_injective L (by
    rw [map_nsmul, hx₀_L, map_zero]; exact hx₀_5)
  have hx₀'_L_5 : 5 • x₀'_L = 0 := map_val_injective L (by
    rw [map_nsmul, hx₀'_L, map_zero]; exact (e x₀).2)
  have hx₀'_L_ne : x₀'_L ≠ 0 := fun h0 ↦ hex₀_ne0 (by rw [← hx₀'_L, h0, map_zero]; rfl)
  refine ⟨redE x₀_L, redE' x₀'_L, ?_, ?_, ?_⟩
  · intro hy₀'
    exact hx₀'_L_ne (hredE'_inj x₀'_L h5k hx₀'_L_5 hy₀')
  · rw [← map_nsmul, hx₀'_L_5, map_zero]
  · intro a hrel
    let τE := Affine.Point.map (W' := E) σL.toAlgHom
    let τE' := Affine.Point.map (W' := E') σL.toAlgHom
    let zL := τE (τE x₀_L) - a • τE x₀_L + (p : ℤ) • x₀_L
    have hzL_5 : 5 • zL = 0 := by
      dsimp only [zL]
      rw [smul_add, smul_sub, ← map_nsmul, ← map_nsmul, hx₀_L_5, map_zero, map_zero,
        smul_comm, ← map_nsmul, hx₀_L_5, map_zero, smul_zero, sub_zero, zero_add,
        smul_comm, hx₀_L_5, smul_zero]
    have hzL_red : redE zL = 0 := by
      dsimp only [zL]
      rw [map_add, map_sub, map_zsmul, map_zsmul, hredE_frob, hredE_frob]
      exact hrel
    have hzL_0 : zL = 0 := hredE_inj zL h5k hzL_5 hzL_red
    have hgal_E : ∀ z : (nsmulAddMonoidHom (α := E.galoisRepresentation.V) 5).ker,
        5 • (E.galoisRepresentation.ρ σ z.1) = 0 := fun z ↦ by
      rw [← map_nsmul]; have := z.2; change 5 • z.1 = 0 at this; rw [this, map_zero]
    let x₁ : (nsmulAddMonoidHom (α := E.galoisRepresentation.V) 5).ker :=
      ⟨E.galoisRepresentation.ρ σ x₀.1, hgal_E x₀⟩
    let x₂ : (nsmulAddMonoidHom (α := E.galoisRepresentation.V) 5).ker :=
      ⟨E.galoisRepresentation.ρ σ x₁.1, hgal_E x₁⟩
    have hmap_x₁ : Affine.Point.map (W' := E) L.val (τE x₀_L) = x₁.1 := by
      rw [point_map_comm_frob L σL σ hσ_agree x₀_L, hx₀_L]; rfl
    have hmap_x₂ : Affine.Point.map (W' := E) L.val (τE (τE x₀_L)) = x₂.1 := by
      rw [point_map_comm_frob L σL σ hσ_agree (τE x₀_L), hmap_x₁]; rfl
    have hrel_E5 : x₂ - a • x₁ + (p : ℤ) • x₀ = 0 := by
      have hmap_zL : Affine.Point.map (W' := E) L.val zL = 0 := by rw [hzL_0, map_zero]
      dsimp only [zL] at hmap_zL
      rw [map_add, map_sub, map_zsmul, map_zsmul, hmap_x₂, hmap_x₁, hx₀_L] at hmap_zL
      exact Subtype.ext hmap_zL
    have hrel_E'5 : e x₂ - a • e x₁ + (p : ℤ) • e x₀ = 0 := by
      have h := congrArg e hrel_E5
      simpa only [map_add, map_sub, map_zsmul, map_zero] using h
    have hex₁ : (e x₁ : E'.galoisRepresentation.V) = E'.galoisRepresentation.ρ σ (e x₀) :=
      he σ x₀ x₁ rfl
    have hex₂ : (e x₂ : E'.galoisRepresentation.V) = E'.galoisRepresentation.ρ σ (e x₁) :=
      he σ x₁ x₂ rfl
    have hmap_x₁' : Affine.Point.map (W' := E') L.val (τE' x₀'_L) = (e x₁).1 := by
      rw [point_map_comm_frob L σL σ hσ_agree x₀'_L, hx₀'_L, hex₁]; rfl
    have hmap_x₂' : Affine.Point.map (W' := E') L.val (τE' (τE' x₀'_L)) = (e x₂).1 := by
      rw [point_map_comm_frob L σL σ hσ_agree (τE' x₀'_L), hmap_x₁', hex₂]; rfl
    let zL' := τE' (τE' x₀'_L) - a • τE' x₀'_L + (p : ℤ) • x₀'_L
    have hzL'_0 : zL' = 0 := map_val_injective L (by
      dsimp only [zL']
      rw [map_add, map_sub, map_zsmul, map_zsmul, hmap_x₂', hmap_x₁', hx₀'_L, map_zero]
      exact congrArg Subtype.val hrel_E'5)
    have hzL'_red : redE' zL' = 0 := by rw [hzL'_0, map_zero]
    dsimp only [zL'] at hzL'_red
    rw [map_add, map_sub, map_zsmul, map_zsmul, hredE'_frob, hredE'_frob] at hzL'_red
    exact hzL'_red

end TorsionTransfer

end Mod5Sec3b

-- ============================================================================
-- Section 4a: Function-field height, product formula, and parallelogram law (Hasse infrastructure)
-- ============================================================================

namespace HasseTheorem

open WeierstrassCurve WeierstrassCurve.Affine Polynomial IsDedekindDomain
open scoped Classical Polynomial Polynomial.Bivariate

noncomputable section

section AbstractQuadForm

theorem quad_form_of_parallelogram {G : Type*} [AddCommGroup G] (h : G → ℕ)
    (h0 : h 0 = 0)
    (hneg : ∀ P, h (-P) = h P)
    (hpar : ∀ P Q, h (P + Q) + h (P - Q) = 2 * h P + 2 * h Q)
    (P Q : G) :
    ∀ m n : ℤ,
      (h (m • P + n • Q) : ℤ) =
        m ^ 2 * (h P : ℤ) + m * n * ((h P : ℤ) + (h Q : ℤ) - (h (Q - P) : ℤ)) +
          n ^ 2 * (h Q : ℤ) := by
  have hpar_z (A B : G) :
      (h (A + B) : ℤ) + (h (A - B) : ℤ) = 2 * (h A : ℤ) + 2 * (h B : ℤ) := by
    exact_mod_cast hpar A B
  have hline_nat (A B : G) : ∀ n : ℕ,
      (h ((n : ℤ) • A + B) : ℤ) =
        (n : ℤ) ^ 2 * (h A : ℤ) + (n : ℤ) * ((h (A + B) : ℤ) - (h A : ℤ) - (h B : ℤ)) +
          (h B : ℤ) := by
    have hpair : ∀ n : ℕ,
        ((h ((n : ℤ) • A + B) : ℤ) =
          (n : ℤ) ^ 2 * (h A : ℤ) + (n : ℤ) * ((h (A + B) : ℤ) - (h A : ℤ) - (h B : ℤ)) +
            (h B : ℤ)) ∧
        ((h (((n + 1 : ℕ) : ℤ) • A + B) : ℤ) =
          ((n + 1 : ℕ) : ℤ) ^ 2 * (h A : ℤ) +
            ((n + 1 : ℕ) : ℤ) * ((h (A + B) : ℤ) - (h A : ℤ) - (h B : ℤ)) + (h B : ℤ)) := by
      intro n
      induction n with
      | zero =>
        refine ⟨by simp, by simp; ring⟩
      | succ k ih =>
        refine ⟨ih.2, ?_⟩
        have hstep := hpar_z (((k + 1 : ℕ) : ℤ) • A + B) A
        have h1 : ((k + 1 : ℕ) : ℤ) • A + B + A = ((k + 2 : ℕ) : ℤ) • A + B := by
          rw [show ((k + 2 : ℕ) : ℤ) = ((k + 1 : ℕ) : ℤ) + 1 by omega, add_smul, one_smul]; abel
        have h2 : ((k + 1 : ℕ) : ℤ) • A + B - A = (k : ℤ) • A + B := by
          rw [show ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 by omega, add_smul, one_smul]; abel
        rw [h1, h2, ih.1, ih.2] at hstep
        have hstep' : (h (((k + 1 + 1 : ℕ) : ℤ) • A + B) : ℤ) =
            2 * (((k + 1 : ℕ) : ℤ) ^ 2 * (h A : ℤ) +
              ((k + 1 : ℕ) : ℤ) * ((h (A + B) : ℤ) - (h A : ℤ) - (h B : ℤ)) + (h B : ℤ)) +
            2 * (h A : ℤ) -
            ((k : ℤ) ^ 2 * (h A : ℤ) + (k : ℤ) * ((h (A + B) : ℤ) - (h A : ℤ) - (h B : ℤ)) +
              (h B : ℤ)) := by
          linarith
        rw [hstep']
        push_cast
        ring
    exact fun n ↦ (hpair n).1
  have hline (A B : G) (k : ℤ) :
      (h (k • A + B) : ℤ) =
        k ^ 2 * (h A : ℤ) + k * ((h (A + B) : ℤ) - (h A : ℤ) - (h B : ℤ)) + (h B : ℤ) := by
    rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
    · exact hline_nat A B n
    · have h1 : (-(n : ℤ)) • A + B = (n : ℤ) • (-A) + B := by rw [neg_smul, smul_neg]
      rw [h1, hline_nat (-A) B n, hneg A]
      have hsub : -A + B = B - A := by abel
      have hadd : B + A = A + B := add_comm B A
      have hp := hpar_z B A
      rw [hadd] at hp
      rw [hsub]
      linear_combination (n : ℤ) * hp
  have hzero_mul (A : G) (k : ℤ) : (h (k • A) : ℤ) = k ^ 2 * (h A : ℤ) := by
    have := hline A 0 k
    simp [h0] at this
    exact this
  intro m n
  rw [hline P (n • Q) m, hzero_mul Q n]
  have hcross : (h (P + n • Q) : ℤ) - (h P : ℤ) - n ^ 2 * (h Q : ℤ) =
      n * ((h P : ℤ) + (h Q : ℤ) - (h (Q - P) : ℤ)) := by
    have hln := hline Q P n
    rw [add_comm (n • Q) P] at hln
    have hp := hpar_z Q P
    linear_combination hln + n * hp
  rw [hcross]
  ring

theorem hasse_of_quad_form {G : Type*} [AddCommGroup G] (h : G → ℕ)
    (h0 : h 0 = 0)
    (hneg : ∀ P, h (-P) = h P)
    (hpar : ∀ P Q, h (P + Q) + h (P - Q) = 2 * h P + 2 * h Q)
    (P Q : G) (q N : ℕ)
    (hP : h P = 2) (hQ : h Q = 2 * q) (hQP : h (Q - P) = 2 * N) :
    |(q : ℝ) + 1 - (N : ℝ)| ≤ 2 * Real.sqrt (q : ℝ) := by
  let t : ℤ := (q : ℤ) + 1 - (N : ℤ)
  have hge : (0 : ℤ) ≤ (h ((-t) • P + (2 : ℤ) • Q) : ℤ) := Nat.cast_nonneg _
  rw [quad_form_of_parallelogram h h0 hneg hpar P Q (-t) 2, hP, hQ, hQP] at hge
  push_cast at hge
  have ht2 : t ^ 2 ≤ 4 * (q : ℤ) := by dsimp [t] at hge ⊢; linarith
  have ht2_r : ((q : ℝ) + 1 - (N : ℝ)) ^ 2 ≤ (2 * Real.sqrt (q : ℝ)) ^ 2 := by
    have h1 : ((t : ℝ)) ^ 2 ≤ 4 * (q : ℝ) := by exact_mod_cast ht2
    have h2 : (2 * Real.sqrt (q : ℝ)) ^ 2 = 4 * (q : ℝ) := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg q)]; ring
    rw [h2]
    have ht_r : (t : ℝ) = (q : ℝ) + 1 - (N : ℝ) := by dsimp [t]; push_cast; rfl
    rwa [← ht_r]
  exact abs_le_of_sq_le_sq ht2_r (by positivity)

end AbstractQuadForm

section CoordinateRingDedekind

variable {Ω : Type*} [Field Ω] [IsAlgClosed Ω] (E : WeierstrassCurve.Affine Ω) [E.IsElliptic]

abbrev R (E : WeierstrassCurve.Affine Ω) := E.CoordinateRing
abbrev K (E : WeierstrassCurve.Affine Ω) := E.FunctionField

lemma eval_C_eq_zero_of_equation {x₀ y₀ : Ω} (h : E.Equation x₀ y₀) :
    (E.polynomial.eval (C y₀)).eval x₀ = 0 := by
  have heq := (Affine.equation_iff x₀ y₀).mp h
  simp only [Affine.polynomial, eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C]
  linear_combination heq

def evalPoint {x₀ y₀ : Ω} (h : E.Equation x₀ y₀) : E.CoordinateRing →ₐ[Ω] Ω :=
  (CoordinateRing.quotientXYIdealEquiv (eval_C_eq_zero_of_equation E h)).toAlgHom.comp
    (Ideal.Quotient.mkₐ Ω (CoordinateRing.XYIdeal E x₀ (C y₀)))

lemma ker_evalPoint {x₀ y₀ : Ω} (h : E.Equation x₀ y₀) :
    RingHom.ker (evalPoint E h : E.CoordinateRing →+* Ω) = CoordinateRing.XYIdeal E x₀ (C y₀) := by
  ext f
  change evalPoint E h f = 0 ↔ f ∈ CoordinateRing.XYIdeal E x₀ (C y₀)
  dsimp [evalPoint]
  rw [map_eq_zero_iff _ (CoordinateRing.quotientXYIdealEquiv (eval_C_eq_zero_of_equation E h)).injective]
  exact Ideal.Quotient.eq_zero_iff_mem

lemma evalPoint_XClass {x₀ y₀ : Ω} (h : E.Equation x₀ y₀) (x : Ω) :
    evalPoint E h (CoordinateRing.XClass E x) = x₀ - x := by
  have h1 : CoordinateRing.XClass E x =
      CoordinateRing.XClass E x₀ + algebraMap Ω E.CoordinateRing (x₀ - x) := by
    change CoordinateRing.mk E (C (X - C x)) =
      CoordinateRing.mk E (C (X - C x₀)) + CoordinateRing.mk E (C (C (x₀ - x)))
    rw [← map_add, ← map_add]
    congr 2
    rw [map_sub]; ring
  rw [h1, map_add, AlgHom.commutes]
  have hmem : CoordinateRing.XClass E x₀ ∈ CoordinateRing.XYIdeal E x₀ (C y₀) :=
    Ideal.subset_span (Set.mem_insert _ _)
  have hz : evalPoint E h (CoordinateRing.XClass E x₀) = 0 := by
    rw [← RingHom.mem_ker]; exact (ker_evalPoint E h).symm ▸ hmem
  rw [hz, zero_add]; rfl

lemma evalPoint_YClass {x₀ y₀ : Ω} (h : E.Equation x₀ y₀) (y : Ω) :
    evalPoint E h (CoordinateRing.YClass E (C y)) = y₀ - y := by
  have h1 : CoordinateRing.YClass E (C y) =
      CoordinateRing.YClass E (C y₀) + algebraMap Ω E.CoordinateRing (y₀ - y) := by
    change CoordinateRing.mk E (Y - C (C y)) =
      CoordinateRing.mk E (Y - C (C y₀)) + CoordinateRing.mk E (C (C (y₀ - y)))
    rw [← map_add]
    congr 1
    rw [map_sub, map_sub]; ring
  rw [h1, map_add, AlgHom.commutes]
  have hmem : CoordinateRing.YClass E (C y₀) ∈ CoordinateRing.XYIdeal E x₀ (C y₀) :=
    Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have hz : evalPoint E h (CoordinateRing.YClass E (C y₀)) = 0 := by
    rw [← RingHom.mem_ker]; exact (ker_evalPoint E h).symm ▸ hmem
  rw [hz, zero_add]; rfl

lemma evalPoint_X {x₀ y₀ : Ω} (h : E.Equation x₀ y₀) :
    evalPoint E h (CoordinateRing.mk E (C X)) = x₀ := by
  have : CoordinateRing.mk E (C X) = CoordinateRing.XClass E 0 := by
    simp [CoordinateRing.XClass]
  rw [this, evalPoint_XClass, sub_zero]

lemma evalPoint_Y {x₀ y₀ : Ω} (h : E.Equation x₀ y₀) :
    evalPoint E h (CoordinateRing.mk E Y) = y₀ := by
  have : CoordinateRing.mk E Y = CoordinateRing.YClass E (C 0) := by
    simp [CoordinateRing.YClass]
  rw [this, evalPoint_YClass, sub_zero]

lemma XYIdeal_isMaximal {x₀ y₀ : Ω} (h : E.Equation x₀ y₀) :
    (CoordinateRing.XYIdeal E x₀ (C y₀)).IsMaximal := by
  rw [← ker_evalPoint E h]
  refine RingHom.ker_isMaximal_of_surjective _ fun c ↦ ⟨algebraMap Ω _ c, ?_⟩
  exact (evalPoint E h).commutes c

lemma XYIdeal_injective {x₁ y₁ x₂ y₂ : Ω} (_h₁ : E.Equation x₁ y₁) (h₂ : E.Equation x₂ y₂)
    (heq : CoordinateRing.XYIdeal E x₁ (C y₁) = CoordinateRing.XYIdeal E x₂ (C y₂)) :
    x₁ = x₂ ∧ y₁ = y₂ := by
  have hx_mem : CoordinateRing.XClass E x₁ ∈ CoordinateRing.XYIdeal E x₂ (C y₂) :=
    heq ▸ Ideal.subset_span (Set.mem_insert _ _)
  have hy_mem : CoordinateRing.YClass E (C y₁) ∈ CoordinateRing.XYIdeal E x₂ (C y₂) :=
    heq ▸ Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  rw [← ker_evalPoint E h₂, RingHom.mem_ker] at hx_mem hy_mem
  change evalPoint E h₂ (CoordinateRing.XClass E x₁) = 0 at hx_mem
  change evalPoint E h₂ (CoordinateRing.YClass E (C y₁)) = 0 at hy_mem
  rw [evalPoint_XClass] at hx_mem
  rw [evalPoint_YClass] at hy_mem
  exact ⟨(sub_eq_zero.mp hx_mem).symm, (sub_eq_zero.mp hy_mem).symm⟩

lemma exists_conj_mul_eq_norm (f : E.CoordinateRing) :
    ∃ g : E.CoordinateRing, f * g = CoordinateRing.mk E (C (Algebra.norm (Polynomial Ω) f)) := by
  obtain ⟨p, q, rfl⟩ := CoordinateRing.exists_smul_basis_eq f
  refine ⟨(p - q * (C E.a₁ * X + C E.a₃)) • (1 : E.CoordinateRing) + (-q) • CoordinateRing.mk E Y, ?_⟩
  rw [CoordinateRing.norm_smul_basis]
  have hY : CoordinateRing.mk E Y ^ 2 =
      CoordinateRing.mk E (C (X ^ 3 + C E.a₂ * X ^ 2 + C E.a₄ * X + C E.a₆) -
        C (C E.a₁ * X + C E.a₃) * Y) :=
    AdjoinRoot.mk_eq_mk.mpr ⟨1, by rw [Affine.polynomial]; ring1⟩
  have hY' : CoordinateRing.mk E Y ^ 2 =
      CoordinateRing.mk E (C X) ^ 3 + CoordinateRing.mk E (C (C E.a₂)) * CoordinateRing.mk E (C X) ^ 2 +
        CoordinateRing.mk E (C (C E.a₄)) * CoordinateRing.mk E (C X) + CoordinateRing.mk E (C (C E.a₆)) -
      (CoordinateRing.mk E (C (C E.a₁)) * CoordinateRing.mk E (C X) + CoordinateRing.mk E (C (C E.a₃))) *
        CoordinateRing.mk E Y := by
    simpa only [map_sub, map_mul, map_add, map_pow] using hY
  simp only [CoordinateRing.smul, mul_one, map_sub, map_mul, map_neg, map_add, map_pow]
  linear_combination -(CoordinateRing.mk E (C q)) ^ 2 * hY'

omit [IsAlgClosed Ω] [E.IsElliptic] in
lemma norm_ne_zero_of_ne_zero {f : E.CoordinateRing} (hf : f ≠ 0) :
    Algebra.norm (Polynomial Ω) f ≠ 0 := by
  obtain ⟨p, q, rfl⟩ := CoordinateRing.exists_smul_basis_eq f
  have hne : p ≠ 0 ∨ q ≠ 0 := by
    by_contra h
    have ⟨hp, hq⟩ := not_or.mp h
    rw [not_ne_iff.mp hp, not_ne_iff.mp hq] at hf
    exact hf (by simp)
  intro h0
  have hd := CoordinateRing.degree_norm_smul_basis (W' := E) p q
  rw [h0, degree_zero] at hd
  rcases hne with hp | hq
  · have h1 : (2 • p.degree) ≤ (⊥ : WithBot ℕ) := hd ▸ le_max_left _ _
    rw [le_bot_iff] at h1
    rcases hp' : p.degree with _ | dp
    · exact hp (degree_eq_bot.mp hp')
    · rw [hp'] at h1; exact WithBot.coe_ne_bot h1
  · have h1 : (2 • q.degree + 3) ≤ (⊥ : WithBot ℕ) := hd ▸ le_max_right _ _
    rw [le_bot_iff] at h1
    rcases hq' : q.degree with _ | dq
    · exact hq (degree_eq_bot.mp hq')
    · rw [hq'] at h1; exact WithBot.coe_ne_bot h1

lemma prime_ideal_eq_XYIdeal (P : Ideal E.CoordinateRing) [hP : P.IsPrime] (hP0 : P ≠ ⊥) :
    ∃ x₀ y₀ : Ω, ∃ h : E.Nonsingular x₀ y₀, P = CoordinateRing.XYIdeal E x₀ (C y₀) := by
  obtain ⟨f, hfP, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hP0
  obtain ⟨g, hfg⟩ := exists_conj_mul_eq_norm E f
  set N : (Polynomial Ω) := Algebra.norm (Polynomial Ω) f
  have hN0 : N ≠ 0 := norm_ne_zero_of_ne_zero E hf0
  have hNP : CoordinateRing.mk E (C N) ∈ P := hfg ▸ P.mul_mem_right g hfP
  have hN_deg : 0 < N.natDegree := by
    by_contra hle
    have hd0 : N.natDegree = 0 := Nat.eq_zero_of_not_pos hle
    have hNC : N = C (N.coeff 0) := eq_C_of_natDegree_eq_zero hd0
    have hc0 : N.coeff 0 ≠ 0 := fun hc ↦ hN0 (by rw [hNC, hc, map_zero])
    have hunit : IsUnit (CoordinateRing.mk E (C N)) := by
      rw [hNC]
      exact (IsUnit.mk0 (N.coeff 0) hc0).map ((CoordinateRing.mk E).comp (C.comp C))
    exact hP.ne_top (Ideal.eq_top_of_isUnit_mem P hNP hunit)
  have hsplit := IsAlgClosed.splits N
  have hfac := hsplit.eq_prod_roots
  have hprod_mem : CoordinateRing.mk E (C (N.roots.map fun a ↦ X - C a).prod) ∈ P := by
    have hlead_ne : N.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hN0
    have hlead_u : IsUnit (CoordinateRing.mk E (C (C N.leadingCoeff))) :=
      (IsUnit.mk0 _ hlead_ne).map ((CoordinateRing.mk E).comp (C.comp C))
    have hmul : CoordinateRing.mk E (C (C N.leadingCoeff)) *
        CoordinateRing.mk E (C (N.roots.map fun a ↦ X - C a).prod) ∈ P := by
      rw [← map_mul, ← map_mul, ← hfac]; exact hNP
    exact (hP.mem_or_mem hmul).resolve_left fun h ↦
      hP.ne_top (Ideal.eq_top_of_isUnit_mem P h hlead_u)
  have hex_x : ∃ x₀ : Ω, CoordinateRing.XClass E x₀ ∈ P := by
    have hlist : ∀ s : Multiset Ω,
        CoordinateRing.mk E (C (s.map fun a ↦ X - C a).prod) ∈ P →
        ∃ x₀ ∈ s, CoordinateRing.XClass E x₀ ∈ P := by
      intro s
      induction s using Multiset.induction_on with
      | empty =>
        intro h1
        simp only [Multiset.map_zero, Multiset.prod_zero, map_one] at h1
        exact absurd (Ideal.eq_top_of_isUnit_mem P h1 isUnit_one) hP.ne_top
      | cons a s ih =>
        intro h1
        simp only [Multiset.map_cons, Multiset.prod_cons, map_mul] at h1
        rcases hP.mem_or_mem h1 with ha | hs
        · exact ⟨a, Multiset.mem_cons_self a s, ha⟩
        · obtain ⟨x₀, hx₀, hmem⟩ := ih hs
          exact ⟨x₀, Multiset.mem_cons_of_mem hx₀, hmem⟩
    obtain ⟨x₀, _, hx₀⟩ := hlist N.roots hprod_mem
    exact ⟨x₀, hx₀⟩
  obtain ⟨x₀, hx₀⟩ := hex_x
  let quad : (Polynomial Ω) := X ^ 2 + C (E.a₁ * x₀ + E.a₃) * X - C (x₀ ^ 3 + E.a₂ * x₀ ^ 2 + E.a₄ * x₀ + E.a₆)
  have hquad_deg : quad.degree ≠ 0 := by
    have h1 : quad.natDegree = 2 := by
      dsimp [quad]
      compute_degree!
    intro hd0
    have := natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq hd0)
    omega
  obtain ⟨y₀, hy₀⟩ := IsAlgClosed.exists_root quad hquad_deg
  have heq₀ : E.Equation x₀ y₀ := by
    rw [Affine.equation_iff]
    simp only [quad, IsRoot.def, eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_C] at hy₀
    linear_combination hy₀
  have hns₀ : E.Nonsingular x₀ y₀ :=
    (Affine.equation_iff_nonsingular_of_Δ_ne_zero E.isUnit_Δ.ne_zero).mp heq₀
  have hmul_le : CoordinateRing.XYIdeal E x₀ (C (E.negY x₀ y₀)) *
      CoordinateRing.XYIdeal E x₀ (C y₀) ≤ P := by
    rw [CoordinateRing.XYIdeal_neg_mul hns₀, CoordinateRing.XIdeal, Ideal.span_singleton_le_iff_mem]
    exact hx₀
  rcases hP.mul_le.mp hmul_le with hle | hle
  · have hns_neg : E.Nonsingular x₀ (E.negY x₀ y₀) := (Affine.nonsingular_neg x₀ y₀).mpr hns₀
    have hmax := XYIdeal_isMaximal E hns_neg.1
    exact ⟨x₀, E.negY x₀ y₀, hns_neg, (hmax.eq_of_le hP.ne_top hle).symm⟩
  · have hmax := XYIdeal_isMaximal E heq₀
    exact ⟨x₀, y₀, hns₀, (hmax.eq_of_le hP.ne_top hle).symm⟩

lemma two_torsion_tangent_identity {x₀ y₀ : Ω} (h : E.Nonsingular x₀ y₀)
    (hneg : y₀ = E.negY x₀ y₀) :
    let W_X : Ω := E.a₁ * y₀ - (3 * x₀ ^ 2 + 2 * E.a₂ * x₀ + E.a₄)
    let U : E.CoordinateRing := CoordinateRing.XClass E x₀ ^ 2 +
      (C (3 * x₀ + E.a₂)) • CoordinateRing.XClass E x₀ -
      algebraMap Ω E.CoordinateRing W_X -
      (C E.a₁) • CoordinateRing.YClass E (C y₀)
    W_X ≠ 0 ∧ U ∉ CoordinateRing.XYIdeal E x₀ (C y₀) ∧
      U * CoordinateRing.XClass E x₀ = CoordinateRing.YClass E (C y₀) ^ 2 := by
  intro W_X U
  have hWY : 2 * y₀ + E.a₁ * x₀ + E.a₃ = 0 := by
    rw [Affine.negY] at hneg; linear_combination hneg
  have hWX : W_X ≠ 0 := by
    rcases ((Affine.nonsingular_iff' x₀ y₀).mp h).2 with h1 | h2
    · exact h1
    · exact absurd hWY h2
  have hU_eval : evalPoint E h.1 U = -W_X := by
    dsimp [U]
    have h1 : evalPoint E h.1 (CoordinateRing.XClass E x₀) = 0 := by
      rw [evalPoint_XClass, sub_self]
    have h2 : evalPoint E h.1 (CoordinateRing.YClass E (C y₀)) = 0 := by
      rw [evalPoint_YClass, sub_self]
    have hsmul (c : Ω) (a : E.CoordinateRing) :
        evalPoint E h.1 ((C c : (Polynomial Ω)) • a) = c * evalPoint E h.1 a := by
      rw [CoordinateRing.smul, map_mul]
      have : CoordinateRing.mk E (C (C c)) = algebraMap Ω E.CoordinateRing c := rfl
      rw [this, AlgHom.commutes]; rfl
    rw [map_sub, map_sub, map_add, map_pow, hsmul, hsmul, AlgHom.commutes, h1, h2]
    change 0 ^ 2 + (3 * x₀ + E.a₂) * 0 - W_X - E.a₁ * 0 = -W_X
    ring
  have hU_not : U ∉ CoordinateRing.XYIdeal E x₀ (C y₀) := by
    intro hmem
    rw [← ker_evalPoint E h.1, RingHom.mem_ker] at hmem
    change evalPoint E h.1 U = 0 at hmem
    rw [hU_eval] at hmem
    exact hWX (neg_eq_zero.mp hmem)
  have hid : U * CoordinateRing.XClass E x₀ = CoordinateRing.YClass E (C y₀) ^ 2 := by
    dsimp [U, W_X]
    simp only [CoordinateRing.XClass, CoordinateRing.YClass, CoordinateRing.smul]
    change (CoordinateRing.mk E (C (X - C x₀)) ^ 2 +
        CoordinateRing.mk E (C (C (3 * x₀ + E.a₂))) * CoordinateRing.mk E (C (X - C x₀)) -
        CoordinateRing.mk E (C (C (E.a₁ * y₀ - (3 * x₀ ^ 2 + 2 * E.a₂ * x₀ + E.a₄)))) -
        CoordinateRing.mk E (C (C E.a₁)) * CoordinateRing.mk E (Y - C (C y₀))) *
        CoordinateRing.mk E (C (X - C x₀)) =
      CoordinateRing.mk E (Y - C (C y₀)) ^ 2
    simp only [← map_pow, ← map_mul, ← map_add, ← map_sub]
    apply AdjoinRoot.mk_eq_mk.mpr
    refine ⟨-1, ?_⟩
    have heq0 := (Affine.equation_iff x₀ y₀).mp h.1
    rw [Affine.polynomial]
    have hCeq : (C (C (y₀ ^ 2 + E.a₁ * x₀ * y₀ + E.a₃ * y₀)) : Polynomial (Polynomial Ω)) =
        C (C (x₀ ^ 3 + E.a₂ * x₀ ^ 2 + E.a₄ * x₀ + E.a₆)) :=
      congrArg (C ∘ C) heq0
    have hCWY : (C (C (2 * y₀ + E.a₁ * x₀ + E.a₃)) : Polynomial (Polynomial Ω)) = 0 := by
      rw [hWY, map_zero, map_zero]
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat] at hCeq hCWY ⊢
    linear_combination hCeq + (Y - C (C y₀)) * hCWY
  exact ⟨hWX, hU_not, hid⟩

lemma localization_maximal_isPrincipal (P : Ideal E.CoordinateRing) [hP : P.IsMaximal] :
    (IsLocalRing.maximalIdeal (Localization.AtPrime P)).IsPrincipal := by
  have hP0 : P ≠ ⊥ := by
    intro hbot
    have hX0 : CoordinateRing.XClass E 0 ≠ 0 := CoordinateRing.XClass_ne_zero 0
    have htop : Ideal.span {CoordinateRing.XClass E 0} = ⊤ := by
      by_contra hntop
      have h1 := hP.eq_of_le hntop (by rw [hbot]; exact bot_le)
      rw [hbot] at h1
      exact hX0 (Ideal.span_singleton_eq_bot.mp h1.symm)
    have h1mem : (1 : E.CoordinateRing) ∈ Ideal.span {CoordinateRing.XClass E 0} := by
      rw [htop]; trivial
    obtain ⟨g, hg⟩ := Ideal.mem_span_singleton.mp h1mem
    have hg' : CoordinateRing.XClass E 0 * g = 1 := hg.symm
    have hnorm := congrArg (Algebra.norm (Polynomial Ω)) hg'
    rw [map_mul, map_one] at hnorm
    have hdeg1 : (Algebra.norm (Polynomial Ω) (CoordinateRing.XClass E 0)).degree = 2 := by
      have : CoordinateRing.XClass E 0 =
          (X : (Polynomial Ω)) • (1 : E.CoordinateRing) + (0 : (Polynomial Ω)) • CoordinateRing.mk E Y := by
        simp [CoordinateRing.XClass, CoordinateRing.smul]
      rw [this, CoordinateRing.degree_norm_smul_basis]
      simp [degree_X]
    have hdeg_mul := congrArg Polynomial.degree hnorm
    rw [degree_mul, degree_one, hdeg1] at hdeg_mul
    have hg_ne : Algebra.norm (Polynomial Ω) g ≠ 0 :=
      norm_ne_zero_of_ne_zero E (fun h0 ↦ by simp [h0] at hg')
    rcases hd : (Algebra.norm (Polynomial Ω) g).degree with _ | dg
    · exact hg_ne (degree_eq_bot.mp hd)
    · rw [hd] at hdeg_mul
      change ((2 + dg : ℕ) : WithBot ℕ) = ((0 : ℕ) : WithBot ℕ) at hdeg_mul
      have h0 : 2 + dg = 0 := WithBot.coe_eq_coe.mp hdeg_mul
      omega
  obtain ⟨x₀, y₀, hns, rfl⟩ := prime_ideal_eq_XYIdeal E P hP0
  let Rₚ := Localization.AtPrime (CoordinateRing.XYIdeal E x₀ (C y₀))
  let f : E.CoordinateRing →+* Rₚ := algebraMap E.CoordinateRing Rₚ
  have hmap : IsLocalRing.maximalIdeal Rₚ = Ideal.map f (CoordinateRing.XYIdeal E x₀ (C y₀)) :=
    (Localization.AtPrime.map_eq_maximalIdeal (I := CoordinateRing.XYIdeal E x₀ (C y₀))).symm
  by_cases hneg : y₀ = E.negY x₀ y₀
  · obtain ⟨_, hU_not, hU_eq⟩ := two_torsion_tangent_identity E hns hneg
    let U : E.CoordinateRing := CoordinateRing.XClass E x₀ ^ 2 +
      (C (3 * x₀ + E.a₂)) • CoordinateRing.XClass E x₀ -
      algebraMap Ω E.CoordinateRing (E.a₁ * y₀ - (3 * x₀ ^ 2 + 2 * E.a₂ * x₀ + E.a₄)) -
      (C E.a₁) • CoordinateRing.YClass E (C y₀)
    refine ⟨⟨f (CoordinateRing.YClass E (C y₀)), ?_⟩⟩
    rw [hmap]
    apply le_antisymm
    · rw [Ideal.map_le_iff_le_comap]
      unfold CoordinateRing.XYIdeal
      rw [Ideal.span_le]
      rintro a (rfl | rfl)
      · change f (CoordinateRing.XClass E x₀) ∈ Ideal.span {f (CoordinateRing.YClass E (C y₀))}
        have hU_unit : IsUnit (f U) :=
          IsLocalization.map_units Rₚ
            (⟨U, hU_not⟩ : (CoordinateRing.XYIdeal E x₀ (C y₀)).primeCompl)
        obtain ⟨u, hu⟩ := hU_unit
        have hmul : f U * f (CoordinateRing.XClass E x₀) = f (CoordinateRing.YClass E (C y₀)) ^ 2 := by
          rw [← map_mul, hU_eq, map_pow]
        rw [← hu] at hmul
        have hx_eq : f (CoordinateRing.XClass E x₀) =
            (u⁻¹ : Rₚˣ) * f (CoordinateRing.YClass E (C y₀)) * f (CoordinateRing.YClass E (C y₀)) := by
          have := congrArg (fun z : Rₚ ↦ (u⁻¹ : Rₚˣ) * z) hmul
          simpa [mul_assoc, sq] using this
        rw [hx_eq]
        exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
      · exact Ideal.subset_span rfl
    · rw [Ideal.span_singleton_le_iff_mem]
      exact Ideal.mem_map_of_mem f (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  · refine ⟨⟨f (CoordinateRing.XClass E x₀), ?_⟩⟩
    rw [hmap]
    apply le_antisymm
    · have hYn_not : CoordinateRing.YClass E (C (E.negY x₀ y₀)) ∉ CoordinateRing.XYIdeal E x₀ (C y₀) := by
        intro hmem
        rw [← ker_evalPoint E hns.1, RingHom.mem_ker] at hmem
        change evalPoint E hns.1 (CoordinateRing.YClass E (C (E.negY x₀ y₀))) = 0 at hmem
        rw [evalPoint_YClass] at hmem
        exact hneg (sub_eq_zero.mp hmem)
      have hYn_unit : IsUnit (f (CoordinateRing.YClass E (C (E.negY x₀ y₀)))) :=
        IsLocalization.map_units Rₚ
          (⟨CoordinateRing.YClass E (C (E.negY x₀ y₀)), hYn_not⟩ :
            (CoordinateRing.XYIdeal E x₀ (C y₀)).primeCompl)
      have hmul_map : Ideal.map f (CoordinateRing.XYIdeal E x₀ (C (E.negY x₀ y₀))) *
          Ideal.map f (CoordinateRing.XYIdeal E x₀ (C y₀)) =
          Ideal.span {f (CoordinateRing.XClass E x₀)} := by
        rw [← Ideal.map_mul, CoordinateRing.XYIdeal_neg_mul hns, CoordinateRing.XIdeal,
          Ideal.map_span, Set.image_singleton]
      have htop : Ideal.map f (CoordinateRing.XYIdeal E x₀ (C (E.negY x₀ y₀))) = ⊤ :=
        Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem f
          (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))) hYn_unit
      rw [htop, Ideal.top_mul] at hmul_map
      exact le_of_eq hmul_map
    · rw [Ideal.span_singleton_le_iff_mem]
      exact Ideal.mem_map_of_mem f (Ideal.subset_span (Set.mem_insert _ _))

lemma isDedekindDomain_coordinateRing : IsDedekindDomain E.CoordinateRing := by
  have : Module.Finite (Polynomial Ω) E.CoordinateRing :=
    Module.Finite.of_basis (CoordinateRing.basis E)
  have : Algebra.FiniteType (Polynomial Ω) E.CoordinateRing :=
    Module.Finite.finiteType E.CoordinateRing
  have : IsNoetherianRing E.CoordinateRing :=
    Algebra.FiniteType.isNoetherianRing (Polynomial Ω) E.CoordinateRing
  have hdim : Ring.DimensionLEOne E.CoordinateRing := ⟨fun {P} hP0 hP ↦ by
    obtain ⟨x₀, y₀, hns, rfl⟩ := prime_ideal_eq_XYIdeal E P hP0
    exact XYIdeal_isMaximal E hns.1⟩
  have hic : IsIntegrallyClosed E.CoordinateRing := by
    refine isIntegrallyClosed_ofLocalizationMaximal (R := E.CoordinateRing) fun P hP ↦ ?_
    have hprinc := localization_maximal_isPrincipal E P
    have : IsPrincipalIdealRing (Localization.AtPrime P) :=
      ((tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain
        (R := Localization.AtPrime P)).out 4 0).mp hprinc
    exact inferInstance
  exact { maximalOfPrime := hdim.maximalOfPrime }

end CoordinateRingDedekind

section ValuationsAndProductFormula

variable {Ω : Type*} [Field Ω] [IsAlgClosed Ω] (E : WeierstrassCurve.Affine Ω) [E.IsElliptic]

lemma map_ne_zero_K {f : E.CoordinateRing} (hf : f ≠ 0) :
    algebraMap E.CoordinateRing E.FunctionField f ≠ 0 := by
  rwa [ne_eq, map_eq_zero_iff _ (IsFractionRing.injective E.CoordinateRing E.FunctionField)]

lemma map_base_ne_zero_R {c : Ω} (hc : c ≠ 0) :
    algebraMap Ω E.CoordinateRing c ≠ 0 := by
  rwa [ne_eq, map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective Ω E.CoordinateRing)]

def degR (f : E.CoordinateRing) : ℕ := (Algebra.norm (Polynomial Ω) f).natDegree

lemma degR_mul {f g : E.CoordinateRing} (hf : f ≠ 0) (hg : g ≠ 0) :
    degR E (f * g) = degR E f + degR E g := by
  unfold degR
  rw [map_mul, Polynomial.natDegree_mul (norm_ne_zero_of_ne_zero E hf)
    (norm_ne_zero_of_ne_zero E hg)]

lemma degR_add_le (f g : E.CoordinateRing) :
    degR E (f + g) ≤ max (degR E f) (degR E g) := by
  obtain ⟨p₁, q₁, rfl⟩ := CoordinateRing.exists_smul_basis_eq f
  obtain ⟨p₂, q₂, rfl⟩ := CoordinateRing.exists_smul_basis_eq g
  have hsum : (p₁ • (1 : E.CoordinateRing) + q₁ • CoordinateRing.mk E Y) +
      (p₂ • (1 : E.CoordinateRing) + q₂ • CoordinateRing.mk E Y) =
      (p₁ + p₂) • (1 : E.CoordinateRing) + (q₁ + q₂) • CoordinateRing.mk E Y := by
    rw [add_smul, add_smul]; abel
  unfold degR
  rw [hsum]
  by_cases hfg : (p₁ + p₂) • (1 : E.CoordinateRing) + (q₁ + q₂) • CoordinateRing.mk E Y = 0
  · have : Module.Finite (Polynomial Ω) E.CoordinateRing :=
      Module.Finite.of_basis (CoordinateRing.basis E)
    rw [hfg, Algebra.norm_zero, natDegree_zero]; exact Nat.zero_le _
  have hne : Algebra.norm (Polynomial Ω)
      ((p₁ + p₂) • (1 : E.CoordinateRing) + (q₁ + q₂) • CoordinateRing.mk E Y) ≠ 0 :=
    norm_ne_zero_of_ne_zero E hfg
  have hd_le : (Algebra.norm (Polynomial Ω)
      ((p₁ + p₂) • (1 : E.CoordinateRing) + (q₁ + q₂) • CoordinateRing.mk E Y)).degree ≤
      max (Algebra.norm (Polynomial Ω) (p₁ • (1 : E.CoordinateRing) + q₁ • CoordinateRing.mk E Y)).degree
        (Algebra.norm (Polynomial Ω) (p₂ • (1 : E.CoordinateRing) + q₂ • CoordinateRing.mk E Y)).degree := by
    rw [CoordinateRing.degree_norm_smul_basis, CoordinateRing.degree_norm_smul_basis,
      CoordinateRing.degree_norm_smul_basis]
    have hp : 2 • (p₁ + p₂).degree ≤ max (2 • p₁.degree) (2 • p₂.degree) := by
      have h := degree_add_le p₁ p₂
      rcases le_total p₁.degree p₂.degree with h12 | h21
      · calc 2 • (p₁ + p₂).degree ≤ 2 • p₂.degree :=
              nsmul_le_nsmul_right (h.trans (max_eq_right h12).le) 2
          _ ≤ max (2 • p₁.degree) (2 • p₂.degree) := le_max_right _ _
      · calc 2 • (p₁ + p₂).degree ≤ 2 • p₁.degree :=
              nsmul_le_nsmul_right (h.trans (max_eq_left h21).le) 2
          _ ≤ max (2 • p₁.degree) (2 • p₂.degree) := le_max_left _ _
    have hq : 2 • (q₁ + q₂).degree + 3 ≤ max (2 • q₁.degree + 3) (2 • q₂.degree + 3) := by
      have h := degree_add_le q₁ q₂
      rcases le_total q₁.degree q₂.degree with h12 | h21
      · calc 2 • (q₁ + q₂).degree + 3 ≤ 2 • q₂.degree + 3 :=
              add_le_add (nsmul_le_nsmul_right (h.trans (max_eq_right h12).le) 2) le_rfl
          _ ≤ max (2 • q₁.degree + 3) (2 • q₂.degree + 3) := le_max_right _ _
      · calc 2 • (q₁ + q₂).degree + 3 ≤ 2 • q₁.degree + 3 :=
              add_le_add (nsmul_le_nsmul_right (h.trans (max_eq_left h21).le) 2) le_rfl
          _ ≤ max (2 • q₁.degree + 3) (2 • q₂.degree + 3) := le_max_left _ _
    exact max_le
      (hp.trans (max_le ((le_max_left _ _).trans (le_max_left _ _))
        ((le_max_left _ _).trans (le_max_right _ _))))
      (hq.trans (max_le ((le_max_right _ _).trans (le_max_left _ _))
        ((le_max_right _ _).trans (le_max_right _ _))))
  rw [degree_eq_natDegree hne] at hd_le
  rcases le_max_iff.mp hd_le with h1 | h2
  · exact le_trans (WithBot.coe_le_coe.mp (h1.trans degree_le_natDegree)) (le_max_left _ _)
  · exact le_trans (WithBot.coe_le_coe.mp (h2.trans degree_le_natDegree)) (le_max_right _ _)

lemma degR_algebraMap_base {c : Ω} (hc : c ≠ 0) :
    degR E (algebraMap Ω E.CoordinateRing c) = 0 := by
  have h1 : algebraMap Ω E.CoordinateRing c =
      (C c : Polynomial Ω) • (1 : E.CoordinateRing) + (0 : Polynomial Ω) • CoordinateRing.mk E Y := by
    simp [CoordinateRing.smul]; rfl
  unfold degR
  rw [h1, CoordinateRing.norm_smul_basis]
  simp [← map_pow]

lemma degR_X : degR E (CoordinateRing.mk E (C X)) = 2 := by
  have h1 : CoordinateRing.mk E (C X) =
      (X : Polynomial Ω) • (1 : E.CoordinateRing) + (0 : Polynomial Ω) • CoordinateRing.mk E Y := by
    simp [CoordinateRing.smul]
  unfold degR
  rw [h1, CoordinateRing.norm_smul_basis]
  simp

lemma degR_Y : degR E (CoordinateRing.mk E Y) = 3 := by
  have h1 : CoordinateRing.mk E Y =
      (0 : Polynomial Ω) • (1 : E.CoordinateRing) + (1 : Polynomial Ω) • CoordinateRing.mk E Y := by
    simp
  unfold degR
  rw [h1, CoordinateRing.norm_smul_basis]
  simp only [zero_pow two_ne_zero, zero_mul, sub_zero, one_pow, one_mul, zero_sub, natDegree_neg]
  compute_degree!

def ordInf (u : E.FunctionField) : ℤ :=
  if hu : u = 0 then 0
  else
    let p := (IsLocalization.surj (nonZeroDivisors E.CoordinateRing) u).choose
    (degR E p.2.1 : ℤ) - (degR E p.1 : ℤ)

lemma ordInf_div {f g : E.CoordinateRing} (hf : f ≠ 0) (hg : g ≠ 0) :
    ordInf E (algebraMap E.CoordinateRing E.FunctionField f /
      algebraMap E.CoordinateRing E.FunctionField g) = (degR E g : ℤ) - (degR E f : ℤ) := by
  have hfg : algebraMap E.CoordinateRing E.FunctionField f /
      algebraMap E.CoordinateRing E.FunctionField g ≠ 0 :=
    div_ne_zero (map_ne_zero_K E hf) (map_ne_zero_K E hg)
  unfold ordInf
  rw [dif_neg hfg]
  set p := (IsLocalization.surj (nonZeroDivisors E.CoordinateRing)
    (algebraMap E.CoordinateRing E.FunctionField f /
      algebraMap E.CoordinateRing E.FunctionField g)).choose
  have hp : (algebraMap E.CoordinateRing E.FunctionField f /
      algebraMap E.CoordinateRing E.FunctionField g) *
      algebraMap E.CoordinateRing E.FunctionField p.2.1 =
      algebraMap E.CoordinateRing E.FunctionField p.1 :=
    (IsLocalization.surj (nonZeroDivisors E.CoordinateRing)
      (algebraMap E.CoordinateRing E.FunctionField f /
        algebraMap E.CoordinateRing E.FunctionField g)).choose_spec
  have hgK : algebraMap E.CoordinateRing E.FunctionField g ≠ 0 := map_ne_zero_K E hg
  have heqK : algebraMap E.CoordinateRing E.FunctionField (f * p.2.1) =
      algebraMap E.CoordinateRing E.FunctionField (g * p.1) := by
    rw [map_mul, map_mul]
    have hmul := congrArg (· * algebraMap E.CoordinateRing E.FunctionField g) hp
    change (algebraMap E.CoordinateRing E.FunctionField f /
        algebraMap E.CoordinateRing E.FunctionField g) *
        algebraMap E.CoordinateRing E.FunctionField p.2.1 *
        algebraMap E.CoordinateRing E.FunctionField g =
      algebraMap E.CoordinateRing E.FunctionField p.1 *
        algebraMap E.CoordinateRing E.FunctionField g at hmul
    rw [mul_right_comm, div_mul_cancel₀ _ hgK] at hmul
    rw [mul_comm (algebraMap _ _ g)]; exact hmul
  have heqR : f * p.2.1 = g * p.1 := IsFractionRing.injective E.CoordinateRing E.FunctionField heqK
  have hp2 : p.2.1 ≠ 0 := nonZeroDivisors.ne_zero p.2.2
  have hp1 : p.1 ≠ 0 := fun h0 ↦ mul_ne_zero hf hp2 (by rw [heqR, h0, mul_zero])
  have hd := congrArg (degR E) heqR
  rw [degR_mul E hf hp2, degR_mul E hg hp1] at hd
  change (degR E p.2.1 : ℤ) - (degR E p.1 : ℤ) = (degR E g : ℤ) - (degR E f : ℤ)
  omega

lemma ordInf_algebraMap {f : E.CoordinateRing} (hf : f ≠ 0) :
    ordInf E (algebraMap E.CoordinateRing E.FunctionField f) = -(degR E f : ℤ) := by
  have h1 : algebraMap E.CoordinateRing E.FunctionField f =
      algebraMap E.CoordinateRing E.FunctionField f /
      algebraMap E.CoordinateRing E.FunctionField 1 := by simp
  rw [h1, ordInf_div E hf one_ne_zero]
  have hd1 : degR E 1 = 0 := by unfold degR; simp
  rw [hd1]; omega

lemma ordInf_algebraMap_base {c : Ω} (hc : c ≠ 0) :
    ordInf E (algebraMap Ω E.FunctionField c) = 0 := by
  rw [IsScalarTower.algebraMap_apply Ω E.CoordinateRing E.FunctionField]
  have hcR : algebraMap Ω E.CoordinateRing c ≠ 0 := map_base_ne_zero_R E hc
  rw [ordInf_algebraMap E hcR, degR_algebraMap_base E hc]
  rfl

lemma ordInf_mul {u w : E.FunctionField} (hu : u ≠ 0) (hw : w ≠ 0) :
    ordInf E (u * w) = ordInf E u + ordInf E w := by
  obtain ⟨f₁, g₁, hg₁, rfl⟩ := IsFractionRing.div_surjective (A := E.CoordinateRing) u
  obtain ⟨f₂, g₂, hg₂, rfl⟩ := IsFractionRing.div_surjective (A := E.CoordinateRing) w
  have hg₁' : g₁ ≠ 0 := nonZeroDivisors.ne_zero hg₁
  have hg₂' : g₂ ≠ 0 := nonZeroDivisors.ne_zero hg₂
  have hf₁ : f₁ ≠ 0 := fun h0 ↦ hu (by simp [h0])
  have hf₂ : f₂ ≠ 0 := fun h0 ↦ hw (by simp [h0])
  rw [div_mul_div_comm, ← map_mul, ← map_mul,
    ordInf_div E (mul_ne_zero hf₁ hf₂) (mul_ne_zero hg₁' hg₂'),
    ordInf_div E hf₁ hg₁', ordInf_div E hf₂ hg₂',
    degR_mul E hf₁ hf₂, degR_mul E hg₁' hg₂']
  push_cast; ring

lemma ordInf_add_ge {u w : E.FunctionField} (hu : u ≠ 0) (hw : w ≠ 0) (huw : u + w ≠ 0) :
    min (ordInf E u) (ordInf E w) ≤ ordInf E (u + w) := by
  obtain ⟨f₁, g₁, hg₁, rfl⟩ := IsFractionRing.div_surjective (A := E.CoordinateRing) u
  obtain ⟨f₂, g₂, hg₂, rfl⟩ := IsFractionRing.div_surjective (A := E.CoordinateRing) w
  have hg₁' : g₁ ≠ 0 := nonZeroDivisors.ne_zero hg₁
  have hg₂' : g₂ ≠ 0 := nonZeroDivisors.ne_zero hg₂
  have hf₁ : f₁ ≠ 0 := fun h0 ↦ hu (by simp [h0])
  have hf₂ : f₂ ≠ 0 := fun h0 ↦ hw (by simp [h0])
  have hsum : algebraMap E.CoordinateRing E.FunctionField f₁ / algebraMap _ _ g₁ +
      algebraMap E.CoordinateRing E.FunctionField f₂ / algebraMap _ _ g₂ =
      algebraMap E.CoordinateRing E.FunctionField (f₁ * g₂ + f₂ * g₁) /
        algebraMap E.CoordinateRing E.FunctionField (g₁ * g₂) := by
    have h1 : algebraMap E.CoordinateRing E.FunctionField g₁ ≠ 0 := map_ne_zero_K E hg₁'
    have h2 : algebraMap E.CoordinateRing E.FunctionField g₂ ≠ 0 := map_ne_zero_K E hg₂'
    rw [div_add_div _ _ h1 h2, ← map_mul, ← map_mul, ← map_add, ← map_mul, mul_comm g₁ f₂]
  have hnum : f₁ * g₂ + f₂ * g₁ ≠ 0 := fun h0 ↦ huw (by rw [hsum, h0, map_zero, zero_div])
  rw [hsum, ordInf_div E hnum (mul_ne_zero hg₁' hg₂'), ordInf_div E hf₁ hg₁', ordInf_div E hf₂ hg₂',
    degR_mul E hg₁' hg₂']
  have hle := degR_add_le E (f₁ * g₂) (f₂ * g₁)
  rw [degR_mul E hf₁ hg₂', degR_mul E hf₂ hg₁'] at hle
  omega

lemma ordInf_neg (u : E.FunctionField) : ordInf E (-u) = ordInf E u := by
  by_cases hu : u = 0
  · simp [hu]
  · have h1 : -u = algebraMap Ω E.FunctionField (-1) * u := by simp
    rw [h1, ordInf_mul E (by simp) hu, ordInf_algebraMap_base E (by norm_num), zero_add]

lemma ordInf_inv {u : E.FunctionField} (hu : u ≠ 0) : ordInf E u⁻¹ = -ordInf E u := by
  have h1 := ordInf_mul E hu (inv_ne_zero hu)
  rw [mul_inv_cancel₀ hu, show (1 : E.FunctionField) = algebraMap Ω E.FunctionField 1 from
    (map_one _).symm, ordInf_algebraMap_base E one_ne_zero] at h1
  omega

lemma ordInf_div_field {u w : E.FunctionField} (hu : u ≠ 0) (hw : w ≠ 0) :
    ordInf E (u / w) = ordInf E u - ordInf E w := by
  rw [div_eq_mul_inv, ordInf_mul E hu (inv_ne_zero hw), ordInf_inv E hw]; ring

lemma ordInf_pow {u : E.FunctionField} (hu : u ≠ 0) (n : ℕ) :
    ordInf E (u ^ n) = (n : ℤ) * ordInf E u := by
  induction n with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul,
      show (1 : E.FunctionField) = algebraMap Ω E.FunctionField 1 from (map_one _).symm,
      ordInf_algebraMap_base E one_ne_zero]
  | succ k ih =>
    rw [pow_succ, ordInf_mul E (pow_ne_zero k hu) hu, ih]
    push_cast; ring

section FinitePlaces

local instance instDedekindCoord : IsDedekindDomain E.CoordinateRing :=
  isDedekindDomain_coordinateRing E

def ordFin (v : HeightOneSpectrum E.CoordinateRing) (u : E.FunctionField) : ℤ :=
  if u = 0 then 0 else -((v.valuation E.FunctionField u).log)

lemma ordFin_algebraMap (v : HeightOneSpectrum E.CoordinateRing)
    {f : E.CoordinateRing} (hf : f ≠ 0) :
    ordFin E v (algebraMap E.CoordinateRing E.FunctionField f) =
      (multiplicity v.asIdeal (Ideal.span {f}) : ℤ) := by
  have hfK : algebraMap E.CoordinateRing E.FunctionField f ≠ 0 := map_ne_zero_K E hf
  unfold ordFin
  rw [if_neg hfK, HeightOneSpectrum.valuation_of_algebraMap,
    HeightOneSpectrum.intValuation_eq_exp_neg_multiplicity v hf, WithZero.log_exp, neg_neg]

lemma ordFin_mul (v : HeightOneSpectrum E.CoordinateRing)
    {u w : E.FunctionField} (hu : u ≠ 0) (hw : w ≠ 0) :
    ordFin E v (u * w) = ordFin E v u + ordFin E v w := by
  unfold ordFin
  rw [if_neg (mul_ne_zero hu hw), if_neg hu, if_neg hw, map_mul,
    WithZero.log_mul (by simp [hu]) (by simp [hw])]
  ring

lemma ordFin_inv (v : HeightOneSpectrum E.CoordinateRing)
    {u : E.FunctionField} (hu : u ≠ 0) :
    ordFin E v u⁻¹ = -ordFin E v u := by
  unfold ordFin
  rw [if_neg (inv_ne_zero hu), if_neg hu, map_inv₀, WithZero.log_inv, neg_neg]

lemma ordFin_div (v : HeightOneSpectrum E.CoordinateRing)
    {u w : E.FunctionField} (hu : u ≠ 0) (hw : w ≠ 0) :
    ordFin E v (u / w) = ordFin E v u - ordFin E v w := by
  rw [div_eq_mul_inv, ordFin_mul E v hu (inv_ne_zero hw), ordFin_inv E v hw]; ring

lemma ordFin_pow (v : HeightOneSpectrum E.CoordinateRing)
    {u : E.FunctionField} (hu : u ≠ 0) (n : ℕ) :
    ordFin E v (u ^ n) = (n : ℤ) * ordFin E v u := by
  unfold ordFin
  rw [if_neg (pow_ne_zero n hu), if_neg hu, map_pow, WithZero.log_pow, nsmul_eq_mul]
  ring

lemma ordFin_algebraMap_base (v : HeightOneSpectrum E.CoordinateRing)
    {c : Ω} (hc : c ≠ 0) :
    ordFin E v (algebraMap Ω E.FunctionField c) = 0 := by
  rw [IsScalarTower.algebraMap_apply Ω E.CoordinateRing E.FunctionField]
  have hcR : algebraMap Ω E.CoordinateRing c ≠ 0 := map_base_ne_zero_R E hc
  unfold ordFin
  rw [if_neg (map_ne_zero_K E hcR), HeightOneSpectrum.valuation_of_algebraMap]
  have hu : IsUnit (algebraMap Ω E.CoordinateRing c) := (IsUnit.mk0 c hc).map _
  have hnot : algebraMap Ω E.CoordinateRing c ∉ v.asIdeal :=
    fun hm ↦ v.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hm hu)
  rw [HeightOneSpectrum.intValuation_eq_one_iff.mpr hnot]
  simp

lemma ordFin_neg (v : HeightOneSpectrum E.CoordinateRing) (u : E.FunctionField) :
    ordFin E v (-u) = ordFin E v u := by
  by_cases hu : u = 0
  · simp [hu]
  · have h1 : -u = algebraMap Ω E.FunctionField (-1) * u := by simp
    rw [h1, ordFin_mul E v (by simp) hu, ordFin_algebraMap_base E v (by norm_num), zero_add]

lemma ordFin_add_ge (v : HeightOneSpectrum E.CoordinateRing)
    {u w : E.FunctionField} (hu : u ≠ 0) (hw : w ≠ 0) (huw : u + w ≠ 0) :
    min (ordFin E v u) (ordFin E v w) ≤ ordFin E v (u + w) := by
  unfold ordFin
  rw [if_neg hu, if_neg hw, if_neg huw]
  have hle := (v.valuation E.FunctionField).map_add_le_max' u w
  have hu0 : v.valuation E.FunctionField u ≠ 0 := by simp [hu]
  have hw0 : v.valuation E.FunctionField w ≠ 0 := by simp [hw]
  have huw0 : v.valuation E.FunctionField (u + w) ≠ 0 := by simp [huw]
  rcases le_max_iff.mp hle with h1 | h2
  · have hlog := (WithZero.log_le_log huw0 hu0).mpr h1
    exact le_trans (min_le_left _ _) (neg_le_neg hlog)
  · have hlog := (WithZero.log_le_log huw0 hw0).mpr h2
    exact le_trans (min_le_right _ _) (neg_le_neg hlog)

lemma ordFin_algebraMap_support_finite {f : E.CoordinateRing} (hf : f ≠ 0) :
    (Function.support fun v : HeightOneSpectrum E.CoordinateRing ↦
      ordFin E v (algebraMap E.CoordinateRing E.FunctionField f)).Finite := by
  have hI0 : Ideal.span {f} ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp hf
  have hfin : {v : HeightOneSpectrum E.CoordinateRing | v.asIdeal ∣ Ideal.span {f}}.Finite := by
    let s : Finset (Ideal E.CoordinateRing) :=
      (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {f})).toFinset
    refine (s.finite_toSet.preimage (HeightOneSpectrum.asIdeal_injective.injOn)).subset ?_
    intro v hv
    simp only [Set.mem_setOf_eq] at hv
    simp only [Set.mem_preimage, Finset.mem_coe, Multiset.mem_toFinset, s]
    obtain ⟨q, hq_mem, hq_assoc⟩ :=
      UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd hI0 v.irreducible hv
    rw [associated_iff_eq.mp hq_assoc]
    exact hq_mem
  refine hfin.subset fun v hv ↦ ?_
  simp only [Function.mem_support, ne_eq, ordFin_algebraMap E v hf] at hv
  simp only [Set.mem_ofPred_eq]
  have hpos : 1 ≤ multiplicity v.asIdeal (Ideal.span {f}) := by omega
  have hd : v.asIdeal ^ 1 ∣ Ideal.span {f} :=
    pow_dvd_iff_le_emultiplicity.mpr (by
      rw [(FiniteMultiplicity.of_prime_left v.prime hI0).emultiplicity_eq_multiplicity]
      exact_mod_cast hpos)
  rwa [pow_one] at hd

lemma ordFin_support_finite {u : E.FunctionField} (hu : u ≠ 0) :
    (Function.support (fun v : HeightOneSpectrum E.CoordinateRing ↦ ordFin E v u)).Finite := by
  obtain ⟨f, g, hg, rfl⟩ := IsFractionRing.div_surjective (A := E.CoordinateRing) u
  have hg' : g ≠ 0 := nonZeroDivisors.ne_zero hg
  have hf : f ≠ 0 := fun h0 ↦ hu (by simp [h0])
  refine ((ordFin_algebraMap_support_finite E hf).union
    (ordFin_algebraMap_support_finite E hg')).subset fun v hv ↦ ?_
  simp only [Function.mem_support, ne_eq,
    ordFin_div E v (map_ne_zero_K E hf) (map_ne_zero_K E hg')] at hv
  by_contra hnot
  simp only [Set.mem_union, Function.mem_support, ne_eq, not_or, not_not] at hnot
  exact hv (by rw [hnot.1, hnot.2, sub_self])

lemma finrank_quotient_prime_pow (v : HeightOneSpectrum E.CoordinateRing) (e : ℕ) :
    Module.Finite Ω (E.CoordinateRing ⧸ v.asIdeal ^ e) ∧
      Module.finrank Ω (E.CoordinateRing ⧸ v.asIdeal ^ e) = e := by
  induction e with
  | zero =>
    have htop : v.asIdeal ^ 0 = ⊤ := by rw [pow_zero, Ideal.one_eq_top]
    rw [htop]
    have hsub : Subsingleton (E.CoordinateRing ⧸ (⊤ : Ideal E.CoordinateRing)) :=
      Submodule.Quotient.subsingleton_iff.mpr rfl
    exact ⟨⟨⟨∅, by ext x; simp [Subsingleton.elim x 0]⟩⟩, Module.finrank_zero_of_subsingleton⟩
  | succ k ih =>
    obtain ⟨hfin_k, hrk_k⟩ := ih
    have hle : v.asIdeal ^ (k + 1) ≤ v.asIdeal ^ k := Ideal.pow_le_pow_right (Nat.le_succ k)
    let π : (E.CoordinateRing ⧸ v.asIdeal ^ (k + 1)) →ₗ[Ω] (E.CoordinateRing ⧸ v.asIdeal ^ k) :=
      (Submodule.factor hle).restrictScalars Ω
    have hπ_surj : Function.Surjective π := Submodule.factor_surjective hle
    have hlt : v.asIdeal ^ (k + 1) < v.asIdeal ^ k := by
      refine lt_of_le_of_ne hle fun heq ↦ ?_
      have h1 : v.asIdeal ^ k * v.asIdeal = v.asIdeal ^ k * ⊤ := by
        rw [← pow_succ, heq, Ideal.mul_top]
      have hne0 : v.asIdeal ^ k ≠ ⊥ := pow_ne_zero k v.ne_bot
      exact v.isPrime.ne_top ((mul_left_cancel₀ hne0 h1).symm ▸ rfl)
    obtain ⟨a, ha_mem, ha_nmem⟩ := SetLike.exists_of_lt hlt
    have ha0 : a ≠ 0 := fun h0 ↦ ha_nmem (h0 ▸ Ideal.zero_mem _)
    have hmult_a : multiplicity v.asIdeal (Ideal.span {a}) = k := by
      have hge : k ≤ multiplicity v.asIdeal (Ideal.span {a}) := by
        have hd : v.asIdeal ^ k ∣ Ideal.span {a} :=
          Ideal.dvd_iff_le.mpr (Ideal.span_singleton_le_iff_mem _ |>.mpr ha_mem)
        exact (FiniteMultiplicity.of_prime_left v.prime
          (mt Ideal.span_singleton_eq_bot.mp ha0)).le_multiplicity_of_pow_dvd hd
      have hlt' : ¬ (k + 1 ≤ multiplicity v.asIdeal (Ideal.span {a})) := by
        intro hle1
        have hd : v.asIdeal ^ (k + 1) ∣ Ideal.span {a} :=
          pow_dvd_iff_le_emultiplicity.mpr (by
            rw [(FiniteMultiplicity.of_prime_left v.prime
              (mt Ideal.span_singleton_eq_bot.mp ha0)).emultiplicity_eq_multiplicity]
            exact_mod_cast hle1)
        exact ha_nmem ((Ideal.span_singleton_le_iff_mem _).mp (Ideal.dvd_iff_le.mp hd))
      omega
    have hsup : Ideal.span {a} ⊔ v.asIdeal ^ (k + 1) = v.asIdeal ^ k := by
      have hle_sup : Ideal.span {a} ⊔ v.asIdeal ^ (k + 1) ≤ v.asIdeal ^ k :=
        sup_le ((Ideal.span_singleton_le_iff_mem _).mpr ha_mem) hle
      have hne_bot : Ideal.span {a} ⊔ v.asIdeal ^ (k + 1) ≠ ⊥ :=
        fun h0 ↦ ha0 (Ideal.span_singleton_eq_bot.mp (le_bot_iff.mp (le_sup_left.trans h0.le)))
      have hfac := Ideal.finprod_heightOneSpectrum_pow_multiplicity hne_bot
      rw [← hfac]
      have hmul_eq : ∀ w : HeightOneSpectrum E.CoordinateRing,
          multiplicity w.asIdeal (Ideal.span {a} ⊔ v.asIdeal ^ (k + 1)) =
            if w = v then k else 0 := by
        intro w
        by_cases hw : w = v
        · subst hw
          rw [if_pos rfl]
          have hge1 : k ≤ multiplicity w.asIdeal (Ideal.span {a} ⊔ w.asIdeal ^ (k + 1)) :=
            (FiniteMultiplicity.of_prime_left w.prime hne_bot).le_multiplicity_of_pow_dvd
              (Ideal.dvd_iff_le.mpr hle_sup)
          have hle1 : multiplicity w.asIdeal (Ideal.span {a} ⊔ w.asIdeal ^ (k + 1)) ≤ k := by
            by_contra hgt
            have hge2 : k + 1 ≤ multiplicity w.asIdeal (Ideal.span {a} ⊔ w.asIdeal ^ (k + 1)) := by omega
            have hd2 : w.asIdeal ^ (k + 1) ∣ Ideal.span {a} ⊔ w.asIdeal ^ (k + 1) :=
              pow_dvd_iff_le_emultiplicity.mpr (by
                rw [(FiniteMultiplicity.of_prime_left w.prime hne_bot).emultiplicity_eq_multiplicity]
                exact_mod_cast hge2)
            exact ha_nmem ((Ideal.dvd_iff_le.mp hd2) (Ideal.mem_sup_left (Ideal.subset_span rfl)))
          omega
        · rw [if_neg hw]
          by_contra hne0
          have hge1 : 1 ≤ multiplicity w.asIdeal (Ideal.span {a} ⊔ v.asIdeal ^ (k + 1)) := by omega
          have hd1 : w.asIdeal ^ 1 ∣ Ideal.span {a} ⊔ v.asIdeal ^ (k + 1) :=
            pow_dvd_iff_le_emultiplicity.mpr (by
              rw [(FiniteMultiplicity.of_prime_left w.prime hne_bot).emultiplicity_eq_multiplicity]
              exact_mod_cast hge1)
          rw [pow_one, Ideal.dvd_iff_le] at hd1
          have hvle : v.asIdeal ^ (k + 1) ≤ w.asIdeal := le_sup_right.trans hd1
          have hvle' : v.asIdeal ≤ w.asIdeal := w.isPrime.le_of_pow_le hvle
          exact hw (HeightOneSpectrum.ext (v.isMaximal.eq_of_le w.isPrime.ne_top hvle').symm)
      have hterm : (fun w : HeightOneSpectrum E.CoordinateRing ↦
          w.asIdeal ^ multiplicity w.asIdeal (Ideal.span {a} ⊔ v.asIdeal ^ (k + 1))) =
          (fun w ↦ if w = v then v.asIdeal ^ k else (1 : Ideal E.CoordinateRing)) := by
        funext w
        rw [hmul_eq w]
        split_ifs with hw
        · subst hw; rfl
        · exact pow_zero _
      rw [hterm, finprod_eq_single _ v (fun w hw ↦ if_neg hw), if_pos rfl]
    let ψ : E.CoordinateRing →ₗ[Ω] LinearMap.ker π :=
      { toFun := fun r ↦ ⟨Ideal.Quotient.mk (v.asIdeal ^ (k + 1)) (a * r), by
          change Ideal.Quotient.mk (v.asIdeal ^ k) (a * r) = 0
          rw [Ideal.Quotient.eq_zero_iff_mem]
          exact Ideal.mul_mem_right r _ ha_mem⟩
        map_add' := fun r₁ r₂ ↦ by ext; simp [mul_add]
        map_smul' := fun c r ↦ by ext; simp [Algebra.smul_def, mul_left_comm] }
    have hψ_surj : Function.Surjective ψ := by
      rintro ⟨x, hx⟩
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
      have hb : b ∈ v.asIdeal ^ k := Ideal.Quotient.eq_zero_iff_mem.mp hx
      rw [← hsup, Submodule.mem_sup] at hb
      obtain ⟨y, hy, z, hz, rfl⟩ := hb
      obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp hy
      refine ⟨r, Subtype.ext ?_⟩
      change Ideal.Quotient.mk (v.asIdeal ^ (k + 1)) (a * r) =
        Ideal.Quotient.mk (v.asIdeal ^ (k + 1)) (a * r + z)
      rw [map_add, Ideal.Quotient.eq_zero_iff_mem.mpr hz, add_zero]
    have hψ_ker : LinearMap.ker ψ = v.asIdeal.restrictScalars Ω := by
      ext r
      rw [LinearMap.mem_ker, Subtype.ext_iff]
      change Ideal.Quotient.mk (v.asIdeal ^ (k + 1)) (a * r) = 0 ↔ r ∈ v.asIdeal
      rw [Ideal.Quotient.eq_zero_iff_mem]
      by_cases hr : r = 0
      · simp [hr]
      constructor
      · intro har
        have h1 : ordFin E v (algebraMap E.CoordinateRing E.FunctionField (a * r)) ≥ k + 1 := by
          rw [ordFin_algebraMap E v (mul_ne_zero ha0 hr)]
          have hd : v.asIdeal ^ (k + 1) ∣ Ideal.span {a * r} :=
            Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr har)
          exact_mod_cast (FiniteMultiplicity.of_prime_left v.prime
            (mt Ideal.span_singleton_eq_bot.mp (mul_ne_zero ha0 hr))).le_multiplicity_of_pow_dvd hd
        rw [map_mul, ordFin_mul E v (map_ne_zero_K E ha0) (map_ne_zero_K E hr),
          ordFin_algebraMap E v ha0, ordFin_algebraMap E v hr, hmult_a] at h1
        have hge1 : 1 ≤ multiplicity v.asIdeal (Ideal.span {r}) := by omega
        have hd1 : v.asIdeal ^ 1 ∣ Ideal.span {r} :=
          pow_dvd_iff_le_emultiplicity.mpr (by
            rw [(FiniteMultiplicity.of_prime_left v.prime
              (mt Ideal.span_singleton_eq_bot.mp hr)).emultiplicity_eq_multiplicity]
            exact_mod_cast hge1)
        rw [pow_one, Ideal.dvd_iff_le] at hd1
        exact (Ideal.span_singleton_le_iff_mem _).mp hd1
      · intro hr_mem
        rw [pow_succ]
        exact Ideal.mul_mem_mul ha_mem hr_mem
    have hker_iso : (E.CoordinateRing ⧸ v.asIdeal) ≃ₗ[Ω] LinearMap.ker π :=
      (Submodule.quotEquivOfEq _ _ hψ_ker.symm).trans (LinearMap.quotKerEquivOfSurjective ψ hψ_surj)
    obtain ⟨x₀, y₀, hns, hv_eq⟩ := prime_ideal_eq_XYIdeal E v.asIdeal v.ne_bot
    have hquot_iso : (E.CoordinateRing ⧸ v.asIdeal) ≃ₗ[Ω] Ω :=
      (Ideal.quotientEquivAlgOfEq Ω hv_eq).toLinearEquiv.trans
        (CoordinateRing.quotientXYIdealEquiv (eval_C_eq_zero_of_equation E hns.1)).toLinearEquiv
    have hker_iso_Ω : LinearMap.ker π ≃ₗ[Ω] Ω := hker_iso.symm.trans hquot_iso
    have : Module.Finite Ω (LinearMap.ker π) := Module.Finite.equiv hker_iso_Ω.symm
    have : Module.Finite Ω ((E.CoordinateRing ⧸ v.asIdeal ^ (k + 1)) ⧸ LinearMap.ker π) :=
      Module.Finite.equiv (LinearMap.quotKerEquivOfSurjective π hπ_surj).symm
    have hfin_succ : Module.Finite Ω (E.CoordinateRing ⧸ v.asIdeal ^ (k + 1)) :=
      Module.Finite.of_submodule_quotient (LinearMap.ker π)
    have hrk_ker : Module.finrank Ω (LinearMap.ker π) = 1 := by
      rw [hker_iso_Ω.finrank_eq, Module.finrank_self]
    have hrk_succ : Module.finrank Ω (E.CoordinateRing ⧸ v.asIdeal ^ (k + 1)) = k + 1 := by
      have hadd := LinearMap.finrank_range_add_finrank_ker π
      rw [LinearMap.range_eq_top.mpr hπ_surj, finrank_top, hrk_k, hrk_ker] at hadd
      omega
    exact ⟨hfin_succ, hrk_succ⟩

lemma prod_eq_inf_of_pairwise_coprime {ι : Type*} (s : Finset ι)
    (I : ι → Ideal E.CoordinateRing) (hcop : (s : Set ι).Pairwise fun i j ↦ IsCoprime (I i) (I j)) :
    ∏ i ∈ s, I i = s.inf I := by
  induction s using Finset.induction_on with
  | empty => simp [Ideal.one_eq_top]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.inf_insert, ih (hcop.mono (by simp))]
    have ha_cop : IsCoprime (I a) (∏ i ∈ s, I i) :=
      IsCoprime.prod_right fun i hi ↦ hcop (Finset.mem_insert_self a s)
        (Finset.mem_insert_of_mem hi) (fun h ↦ ha (h ▸ hi))
    rw [← ih (hcop.mono (by simp))]
    exact Ideal.mul_eq_inf_of_isCoprime ha_cop

lemma sum_ordFin_eq_degR {f : E.CoordinateRing} (hf : f ≠ 0) :
    (∑ᶠ v : HeightOneSpectrum E.CoordinateRing,
      ordFin E v (algebraMap E.CoordinateRing E.FunctionField f)) = (degR E f : ℤ) := by
  have hI0 : Ideal.span {f} ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp hf
  have hfin_supp : (Function.mulSupport fun v : HeightOneSpectrum E.CoordinateRing ↦
      v.asIdeal ^ multiplicity v.asIdeal (Ideal.span {f})).Finite := by
    refine (ordFin_algebraMap_support_finite E hf).subset fun v hv ↦ ?_
    simp only [Function.mem_mulSupport, ne_eq] at hv
    simp only [Function.mem_support, ne_eq, ordFin_algebraMap E v hf]
    intro h0
    apply hv
    have hm0 : multiplicity v.asIdeal (Ideal.span {f}) = 0 := by omega
    rw [hm0, pow_zero]
  let S : Finset (HeightOneSpectrum E.CoordinateRing) := hfin_supp.toFinset
  have hprod : Ideal.span {f} = ∏ v ∈ S, v.asIdeal ^ multiplicity v.asIdeal (Ideal.span {f}) := by
    conv_lhs => rw [← Ideal.finprod_heightOneSpectrum_pow_multiplicity hI0]
    rw [finprod_eq_prod_of_mulSupport_subset]
    intro v hv; exact hfin_supp.mem_toFinset.mpr hv
  have hcop : Pairwise fun v₁ v₂ : S ↦
      IsCoprime (v₁.1.asIdeal ^ multiplicity v₁.1.asIdeal (Ideal.span {f}))
        (v₂.1.asIdeal ^ multiplicity v₂.1.asIdeal (Ideal.span {f})) := by
    intro v₁ v₂ hne
    have hne' : v₁.1 ≠ v₂.1 := fun h ↦ hne (Subtype.ext h)
    have h1 : IsCoprime v₁.1.asIdeal v₂.1.asIdeal :=
      Ideal.isCoprime_iff_sup_eq.mpr
        (v₁.1.isMaximal.coprime_of_ne v₂.1.isMaximal (mt HeightOneSpectrum.ext hne'))
    exact h1.pow
  have hprod_inf : (∏ v ∈ S, v.asIdeal ^ multiplicity v.asIdeal (Ideal.span {f})) =
      ∏ v : S, v.1.asIdeal ^ multiplicity v.1.asIdeal (Ideal.span {f}) :=
    (Finset.prod_coe_sort S _).symm
  have hinf_eq : (⨅ v : S, v.1.asIdeal ^ multiplicity v.1.asIdeal (Ideal.span {f})) =
      ∏ v : S, v.1.asIdeal ^ multiplicity v.1.asIdeal (Ideal.span {f}) := by
    rw [← Finset.inf_univ_eq_iInf]
    exact (prod_eq_inf_of_pairwise_coprime E Finset.univ _ (fun a _ b _ hab ↦ hcop hab)).symm
  let eRing := Ideal.quotientInfRingEquivPiQuotient
    (fun v : S ↦ v.1.asIdeal ^ multiplicity v.1.asIdeal (Ideal.span {f})) hcop
  let ePi : (E.CoordinateRing ⧸ ⨅ v : S, v.1.asIdeal ^ multiplicity v.1.asIdeal (Ideal.span {f})) ≃ₗ[Ω]
      (∀ v : S, E.CoordinateRing ⧸ v.1.asIdeal ^ multiplicity v.1.asIdeal (Ideal.span {f})) :=
    { __ := eRing.toAddEquiv
      map_smul' := fun c x ↦ by
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
        ext v
        have h1 : c • Ideal.Quotient.mk
            (⨅ v : S, v.1.asIdeal ^ multiplicity v.1.asIdeal (Ideal.span {f})) r =
            Ideal.Quotient.mk _ (algebraMap Ω E.CoordinateRing c * r) := by
          rw [Algebra.smul_def]; rfl
        have h2 : c • Ideal.Quotient.mk
            (v.1.asIdeal ^ multiplicity v.1.asIdeal (Ideal.span {f})) r =
            Ideal.Quotient.mk _ (algebraMap Ω E.CoordinateRing c * r) := by
          rw [Algebra.smul_def]; rfl
        simp only [AddEquiv.toFun_eq_coe, RingEquiv.coe_toAddEquiv, RingHom.id_apply,
          Pi.smul_apply, h1]
        simp only [eRing, Ideal.quotientInfRingEquivPiQuotient, RingEquiv.ofBijective_apply]
        change Ideal.Quotient.mk _ (algebraMap Ω E.CoordinateRing c * r) =
          c • Ideal.Quotient.mk _ r
        rw [h2] }
  have heq_I : Ideal.span {f} =
      ⨅ v : S, v.1.asIdeal ^ multiplicity v.1.asIdeal (Ideal.span {f}) := by
    rw [hinf_eq, ← hprod_inf, ← hprod]
  let eCRT : (E.CoordinateRing ⧸ Ideal.span {f}) ≃ₗ[Ω]
      (∀ v : S, E.CoordinateRing ⧸ v.1.asIdeal ^ multiplicity v.1.asIdeal (Ideal.span {f})) :=
    (Ideal.quotientEquivAlgOfEq Ω heq_I).toLinearEquiv.trans ePi
  have : ∀ v : S, Module.Finite Ω
      (E.CoordinateRing ⧸ v.1.asIdeal ^ multiplicity v.1.asIdeal (Ideal.span {f})) :=
    fun v ↦ (finrank_quotient_prime_pow E v.1 _).1
  have hrk : Module.finrank Ω (E.CoordinateRing ⧸ Ideal.span {f}) =
      ∑ v ∈ S, multiplicity v.asIdeal (Ideal.span {f}) := by
    rw [eCRT.finrank_eq, Module.finrank_pi_fintype]
    rw [Finset.sum_congr rfl fun v _ ↦ (finrank_quotient_prime_pow E v.1 _).2]
    exact Finset.sum_coe_sort S (fun v ↦ multiplicity v.asIdeal (Ideal.span {f}))
  have hnorm : Module.finrank Ω (E.CoordinateRing ⧸ Ideal.span {f}) = degR E f :=
    finrank_quotient_span_eq_natDegree_norm (CoordinateRing.basis E) hf
  have hsum_nat : (∑ v ∈ S, (multiplicity v.asIdeal (Ideal.span {f}) : ℤ)) = (degR E f : ℤ) := by
    rw [← Nat.cast_sum, ← hrk, hnorm]
  rw [finsum_eq_sum_of_support_subset _ (fun v hv ↦ by
    simp only [Function.mem_support, ne_eq, ordFin_algebraMap E v hf] at hv
    refine hfin_supp.mem_toFinset.mpr ?_
    simp only [Function.mem_mulSupport, ne_eq]
    intro hpow1
    have hpos : 0 < multiplicity v.asIdeal (Ideal.span {f}) := by omega
    have hle : v.asIdeal ^ multiplicity v.asIdeal (Ideal.span {f}) ≤ v.asIdeal :=
      Ideal.pow_le_self hpos.ne'
    rw [hpow1, Ideal.one_eq_top] at hle
    exact v.isPrime.ne_top (top_le_iff.mp hle))]
  simpa only [ordFin_algebraMap E _ hf] using hsum_nat

lemma product_formula {u : E.FunctionField} (hu : u ≠ 0) :
    (∑ᶠ v : HeightOneSpectrum E.CoordinateRing, ordFin E v u) + ordInf E u = 0 := by
  obtain ⟨f, g, hg, rfl⟩ := IsFractionRing.div_surjective (A := E.CoordinateRing) u
  have hg' : g ≠ 0 := nonZeroDivisors.ne_zero hg
  have hf : f ≠ 0 := fun h0 ↦ hu (by simp [h0])
  have hfK : algebraMap E.CoordinateRing E.FunctionField f ≠ 0 := map_ne_zero_K E hf
  have hgK : algebraMap E.CoordinateRing E.FunctionField g ≠ 0 := map_ne_zero_K E hg'
  have hdiv : (fun v : HeightOneSpectrum E.CoordinateRing ↦
      ordFin E v (algebraMap E.CoordinateRing E.FunctionField f /
        algebraMap E.CoordinateRing E.FunctionField g)) =
      (fun v ↦ ordFin E v (algebraMap E.CoordinateRing E.FunctionField f) -
        ordFin E v (algebraMap E.CoordinateRing E.FunctionField g)) :=
    funext fun v ↦ ordFin_div E v hfK hgK
  rw [hdiv, finsum_sub_distrib (ordFin_algebraMap_support_finite E hf)
      (ordFin_algebraMap_support_finite E hg'),
    sum_ordFin_eq_degR E hf, sum_ordFin_eq_degR E hg', ordInf_div E hf hg']
  ring

lemma emultiplicity_prime_self (v : HeightOneSpectrum E.CoordinateRing) :
    emultiplicity v.asIdeal v.asIdeal = 1 := by
  refine le_antisymm ?_ (pow_dvd_iff_le_emultiplicity.mp (by rw [pow_one]))
  by_contra hgt
  have hge2 : (2 : ℕ∞) ≤ emultiplicity v.asIdeal v.asIdeal := by
    cases hm : emultiplicity v.asIdeal v.asIdeal with
    | top => exact le_top
    | coe n =>
      rw [hm] at hgt
      have hn : 1 < n := by exact_mod_cast lt_of_not_ge hgt
      exact_mod_cast (show 2 ≤ n by omega)
  have hd2 : v.asIdeal ^ 2 ∣ v.asIdeal := pow_dvd_iff_le_emultiplicity.mpr hge2
  rw [Ideal.dvd_iff_le, pow_two] at hd2
  have heq : v.asIdeal * v.asIdeal = v.asIdeal * ⊤ :=
    le_antisymm (Ideal.mul_mono le_rfl le_top) (by rw [Ideal.mul_top]; exact hd2)
  exact v.isPrime.ne_top (mul_left_cancel₀ v.ne_bot heq)

lemma ordFin_XClass_of_ne_negY (v : HeightOneSpectrum E.CoordinateRing)
    {x₀ y₀ : Ω} (hns : E.Nonsingular x₀ y₀) (hv : v.asIdeal = CoordinateRing.XYIdeal E x₀ (C y₀))
    (hneg : y₀ ≠ E.negY x₀ y₀) :
    ordFin E v (algebraMap E.CoordinateRing E.FunctionField (CoordinateRing.XClass E x₀)) = 1 := by
  have hx0 : CoordinateRing.XClass E x₀ ≠ 0 := CoordinateRing.XClass_ne_zero x₀
  rw [ordFin_algebraMap E v hx0]
  have hmul : CoordinateRing.XYIdeal E x₀ (C (E.negY x₀ y₀)) * v.asIdeal =
      Ideal.span {CoordinateRing.XClass E x₀} := by
    rw [hv, CoordinateRing.XYIdeal_neg_mul hns, CoordinateRing.XIdeal]
  have hne : CoordinateRing.XYIdeal E x₀ (C (E.negY x₀ y₀)) ≠ v.asIdeal := by
    intro heq
    rw [hv] at heq
    have hns_neg := (Affine.nonsingular_neg x₀ y₀).mpr hns
    exact hneg (XYIdeal_injective E hns_neg.1 hns.1 heq).2.symm
  have hnot_dvd : ¬ (v.asIdeal ∣ CoordinateRing.XYIdeal E x₀ (C (E.negY x₀ y₀))) := by
    intro hdvd
    rw [Ideal.dvd_iff_le] at hdvd
    have hns_neg := (Affine.nonsingular_neg x₀ y₀).mpr hns
    exact hne ((XYIdeal_isMaximal E hns_neg.1).eq_of_le v.isPrime.ne_top hdvd)
  have h1 : emultiplicity v.asIdeal (Ideal.span {CoordinateRing.XClass E x₀}) = 1 := by
    rw [← hmul, emultiplicity_mul v.prime,
      emultiplicity_prime_self E v,
      emultiplicity_eq_zero.mpr hnot_dvd, zero_add]
  have hfin := (FiniteMultiplicity.of_prime_left v.prime (mt Ideal.span_singleton_eq_bot.mp hx0)).emultiplicity_eq_multiplicity
  rw [h1] at hfin
  have hm1 : multiplicity v.asIdeal (Ideal.span {CoordinateRing.XClass E x₀}) = 1 := by
    exact_mod_cast hfin.symm
  rw [hm1]; rfl

lemma ordFin_YClass_and_XClass_of_eq_negY (v : HeightOneSpectrum E.CoordinateRing)
    {x₀ y₀ : Ω} (hns : E.Nonsingular x₀ y₀) (hv : v.asIdeal = CoordinateRing.XYIdeal E x₀ (C y₀))
    (hneg : y₀ = E.negY x₀ y₀) :
    ordFin E v (algebraMap E.CoordinateRing E.FunctionField (CoordinateRing.YClass E (C y₀))) = 1 ∧
    ordFin E v (algebraMap E.CoordinateRing E.FunctionField (CoordinateRing.XClass E x₀)) = 2 := by
  have hx0 : CoordinateRing.XClass E x₀ ≠ 0 := CoordinateRing.XClass_ne_zero x₀
  have hy0 : CoordinateRing.YClass E (C y₀) ≠ 0 := CoordinateRing.YClass_ne_zero (C y₀)
  have hX2 : ordFin E v (algebraMap E.CoordinateRing E.FunctionField (CoordinateRing.XClass E x₀)) = 2 := by
    rw [ordFin_algebraMap E v hx0]
    have hmul : v.asIdeal * v.asIdeal = Ideal.span {CoordinateRing.XClass E x₀} := by
      rw [hv]; nth_rw 1 [hneg]; rw [CoordinateRing.XYIdeal_neg_mul hns, CoordinateRing.XIdeal]
    have h2 : emultiplicity v.asIdeal (Ideal.span {CoordinateRing.XClass E x₀}) = 2 := by
      rw [← hmul, emultiplicity_mul v.prime, emultiplicity_prime_self E v]
      rfl
    have hfin := (FiniteMultiplicity.of_prime_left v.prime (mt Ideal.span_singleton_eq_bot.mp hx0)).emultiplicity_eq_multiplicity
    rw [h2] at hfin
    have hm2 : multiplicity v.asIdeal (Ideal.span {CoordinateRing.XClass E x₀}) = 2 := by
      exact_mod_cast hfin.symm
    rw [hm2]; rfl
  obtain ⟨_, hU_not, hU_eq⟩ := two_torsion_tangent_identity E hns hneg
  let U : E.CoordinateRing := CoordinateRing.XClass E x₀ ^ 2 +
    (C (3 * x₀ + E.a₂)) • CoordinateRing.XClass E x₀ -
    algebraMap Ω E.CoordinateRing (E.a₁ * y₀ - (3 * x₀ ^ 2 + 2 * E.a₂ * x₀ + E.a₄)) -
    (C E.a₁) • CoordinateRing.YClass E (C y₀)
  have hU_not' : U ∉ v.asIdeal := hv ▸ hU_not
  have hU0 : U ≠ 0 := fun h0 ↦ hU_not' (h0 ▸ Ideal.zero_mem _)
  have hU_ord : ordFin E v (algebraMap E.CoordinateRing E.FunctionField U) = 0 := by
    unfold ordFin
    rw [if_neg (map_ne_zero_K E hU0),
      HeightOneSpectrum.valuation_of_algebraMap,
      HeightOneSpectrum.intValuation_eq_one_iff.mpr hU_not']
    simp
  have hmul_ord := congrArg (fun z ↦ ordFin E v (algebraMap E.CoordinateRing E.FunctionField z)) hU_eq
  change ordFin E v (algebraMap E.CoordinateRing E.FunctionField (U * CoordinateRing.XClass E x₀)) =
    ordFin E v (algebraMap E.CoordinateRing E.FunctionField (CoordinateRing.YClass E (C y₀) ^ 2)) at hmul_ord
  rw [map_mul, map_pow,
    ordFin_mul E v (map_ne_zero_K E hU0) (map_ne_zero_K E hx0),
    ordFin_pow E v (map_ne_zero_K E hy0) 2,
    hU_ord, hX2] at hmul_ord
  exact ⟨by omega, hX2⟩

end FinitePlaces

end ValuationsAndProductFormula


section ParallelogramLaw

open WeierstrassCurve

structure ValOrd (Ω K : Type*) [Field Ω] [Field K] [Algebra Ω K] where
  ord : K → ℤ
  ord_zero : ord 0 = 0
  ord_mul : ∀ {x y : K}, x ≠ 0 → y ≠ 0 → ord (x * y) = ord x + ord y
  ord_add_ge : ∀ {x y : K}, x ≠ 0 → y ≠ 0 → x + y ≠ 0 → min (ord x) (ord y) ≤ ord (x + y)
  ord_base : ∀ {c : Ω}, c ≠ 0 → ord (algebraMap Ω K c) = 0

namespace ValOrd

variable {Ω K : Type*} [Field Ω] [Field K] [Algebra Ω K] (v : ValOrd Ω K)

def pole (x : K) : ℤ :=
  if x = 0 then 0 else max 0 (-v.ord x)

def leOrd (m : ℤ) (x : K) : Prop :=
  x = 0 ∨ m ≤ v.ord x

lemma pole_zero : v.pole 0 = 0 := if_pos rfl

lemma pole_nonneg (x : K) : 0 ≤ v.pole x := by
  unfold pole
  split_ifs
  · exact le_rfl
  · exact le_max_left _ _

lemma ord_one : v.ord 1 = 0 := by
  simpa only [map_one] using v.ord_base (one_ne_zero (α := Ω))

lemma ord_neg (x : K) : v.ord (-x) = v.ord x := by
  by_cases hx : x = 0
  · simp [hx]
  · have h1 : (-1 : Ω) ≠ 0 := neg_ne_zero.mpr one_ne_zero
    have hmul : -x = algebraMap Ω K (-1) * x := by simp
    rw [hmul, v.ord_mul (by simp) hx, v.ord_base h1, zero_add]

lemma ord_pow {x : K} (hx : x ≠ 0) (n : ℕ) : v.ord (x ^ n) = n * v.ord x := by
  induction n with
  | zero => simp [v.ord_one]
  | succ k ih =>
    rw [pow_succ, v.ord_mul (pow_ne_zero k hx) hx, ih]
    push_cast; ring

lemma ord_div {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    v.ord (x / y) = v.ord x - v.ord y := by
  have h := v.ord_mul (div_ne_zero hx hy) hy
  rw [div_mul_cancel₀ x hy] at h
  omega

lemma ord_sub_ge {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x - y ≠ 0) :
    min (v.ord x) (v.ord y) ≤ v.ord (x - y) := by
  rw [sub_eq_add_neg] at hxy ⊢
  simpa only [v.ord_neg] using v.ord_add_ge hx (neg_ne_zero.mpr hy) hxy

lemma ord_add_eq_left {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) (hlt : v.ord x < v.ord y) :
    x + y ≠ 0 ∧ v.ord (x + y) = v.ord x := by
  have hxy : x + y ≠ 0 := by
    intro h0
    have hyx : y = -x := eq_neg_of_add_eq_zero_right h0
    rw [hyx, v.ord_neg] at hlt
    exact lt_irrefl _ hlt
  refine ⟨hxy, le_antisymm ?_ ?_⟩
  · by_contra hgt
    have hlt2 : v.ord x < v.ord (x + y) := lt_of_not_ge hgt
    have h1 : x = (x + y) - y := by ring
    have hge := v.ord_sub_ge hxy hy (by rw [← h1]; exact hx)
    rw [← h1] at hge
    omega
  · have hge := v.ord_add_ge hx hy hxy
    omega

lemma ord_sub_eq_left {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) (hlt : v.ord x < v.ord y) :
    x - y ≠ 0 ∧ v.ord (x - y) = v.ord x := by
  rw [sub_eq_add_neg]
  exact v.ord_add_eq_left hx (neg_ne_zero.mpr hy) (by rwa [v.ord_neg])

lemma pole_base (c : Ω) : v.pole (algebraMap Ω K c) = 0 := by
  by_cases hc : c = 0
  · simp [hc, pole_zero]
  · unfold pole
    rw [if_neg (by simpa only [map_eq_zero] using hc), v.ord_base hc]
    simp

lemma leOrd_zero (m : ℤ) : v.leOrd m 0 := Or.inl rfl

lemma leOrd_of_le {m₁ m₂ : ℤ} {x : K} (h : m₁ ≤ m₂) (hx : v.leOrd m₂ x) :
    v.leOrd m₁ x :=
  hx.elim Or.inl fun hx' ↦ Or.inr (le_trans h hx')

lemma leOrd_base (c : Ω) : v.leOrd 0 (algebraMap Ω K c) := by
  by_cases hc : c = 0
  · left; simp [hc]
  · right; rw [v.ord_base hc]

lemma leOrd_intCast (n : ℤ) : v.leOrd 0 (n : K) := by
  simpa only [map_intCast] using v.leOrd_base (n : Ω)

lemma leOrd_natCast (n : ℕ) : v.leOrd 0 (n : K) := by
  simpa only [map_natCast] using v.leOrd_base (n : Ω)

lemma leOrd_neg_pole (x : K) : v.leOrd (-v.pole x) x := by
  by_cases hx : x = 0
  · exact Or.inl hx
  · right
    unfold pole
    rw [if_neg hx]
    omega

lemma pole_le_of_leOrd {m : ℤ} {x : K} (hm : 0 ≤ m) (hx : v.leOrd (-m) x) :
    v.pole x ≤ m := by
  unfold pole
  split_ifs with h0
  · exact hm
  · rcases hx with rfl | hx'
    · exact absurd rfl h0
    · omega

lemma leOrd_neg {m : ℤ} {x : K} (hx : v.leOrd m x) : v.leOrd m (-x) := by
  rcases hx with rfl | hx'
  · left; simp
  · right; rwa [v.ord_neg]

lemma leOrd_add {m : ℤ} {x y : K} (hx : v.leOrd m x) (hy : v.leOrd m y) :
    v.leOrd m (x + y) := by
  by_cases hxy : x + y = 0
  · exact Or.inl hxy
  · rcases hx with rfl | hx'
    · simpa using hy
    · rcases hy with rfl | hy'
      · exact Or.inr (by simpa using hx')
      · by_cases hx0 : x = 0
        · subst hx0; exact Or.inr (by simpa using hy')
        · by_cases hy0 : y = 0
          · subst hy0; exact Or.inr (by simpa using hx')
          · right; exact le_trans (le_min hx' hy') (v.ord_add_ge hx0 hy0 hxy)

lemma leOrd_sub {m : ℤ} {x y : K} (hx : v.leOrd m x) (hy : v.leOrd m y) :
    v.leOrd m (x - y) := by
  rw [sub_eq_add_neg]
  exact v.leOrd_add hx (v.leOrd_neg hy)

lemma leOrd_mul {m₁ m₂ : ℤ} {x y : K} (hx : v.leOrd m₁ x) (hy : v.leOrd m₂ y) :
    v.leOrd (m₁ + m₂) (x * y) := by
  by_cases hxy : x * y = 0
  · exact Or.inl hxy
  · have hx0 : x ≠ 0 := left_ne_zero_of_mul hxy
    have hy0 : y ≠ 0 := right_ne_zero_of_mul hxy
    rcases hx with rfl | hx'
    · exact absurd rfl hx0
    · rcases hy with rfl | hy'
      · exact absurd rfl hy0
      · right; rw [v.ord_mul hx0 hy0]; omega

lemma leOrd_pow {m : ℤ} {x : K} (hx : v.leOrd m x) (n : ℕ) :
    v.leOrd (n * m) (x ^ n) := by
  induction n with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, pow_zero]
    exact Or.inr (by rw [v.ord_one])
  | succ k ih =>
    rw [pow_succ]
    have h := v.leOrd_mul ih hx
    simpa only [Nat.cast_add, Nat.cast_one, add_mul, one_mul] using h

lemma leOrd_div_of_mul {m : ℤ} {d q c : K} (hd : d ≠ 0) (hc : c = d * q)
    (h : v.leOrd (v.ord d + m) c) : v.leOrd m q := by
  by_cases hq : q = 0
  · exact Or.inl hq
  · rcases h with hc0 | hord
    · exfalso; exact mul_ne_zero hd hq (hc.symm.trans hc0)
    · right; rw [hc, v.ord_mul hd hq] at hord; omega

lemma leOrd_mul_of_div {m : ℤ} {d q c : K} (hd : d ≠ 0) (hc : c = d * q)
    (h : v.leOrd m q) : v.leOrd (v.ord d + m) c := by
  rw [hc]
  exact v.leOrd_mul (Or.inr le_rfl) h

lemma ord_add_eq_of_leOrd {x y : K} (hx : x ≠ 0) (hy : v.leOrd (v.ord x + 1) y) :
    x + y ≠ 0 ∧ v.ord (x + y) = v.ord x := by
  rcases hy with rfl | hy'
  · exact ⟨by simpa using hx, by simp⟩
  · by_cases hy0 : y = 0
    · subst hy0; exact ⟨by simpa using hx, by simp⟩
    · exact v.ord_add_eq_left hx hy0 (by omega)

lemma not_leOrd_of_lt {m : ℤ} {x : K} (hx : x ≠ 0) (hlt : v.ord x < m) :
    ¬ v.leOrd m x := by
  rintro (rfl | hge)
  · exact hx rfl
  · omega

lemma newton_pair (u w : K) :
    v.pole u + v.pole w = max (v.pole (u + w)) (v.pole (u * w)) := by
  by_cases hu : u = 0
  · subst hu; simp [pole_zero, v.pole_nonneg w]
  · by_cases hw : w = 0
    · subst hw; simp [pole_zero, v.pole_nonneg u]
    · have hpu : v.pole u = max 0 (-v.ord u) := if_neg hu
      have hpw : v.pole w = max 0 (-v.ord w) := if_neg hw
      have hpuw : v.pole (u * w) = max 0 (-(v.ord u + v.ord w)) := by
        unfold pole
        rw [if_neg (mul_ne_zero hu hw), v.ord_mul hu hw]
      by_cases ha : 0 ≤ v.ord u
      · by_cases hb : 0 ≤ v.ord w
        · have hs : v.pole (u + w) ≤ 0 :=
            v.pole_le_of_leOrd le_rfl (v.leOrd_add (Or.inr ha) (Or.inr hb))
          have hs0 : v.pole (u + w) = 0 := le_antisymm hs (v.pole_nonneg _)
          rw [hpu, hpw, hpuw, hs0]
          omega
        · have hb' : v.ord w < 0 := lt_of_not_ge hb
          have hadd := v.ord_add_eq_left hw hu (by omega)
          rw [add_comm] at hadd
          have hs : v.pole (u + w) = -v.ord w := by
            unfold pole; rw [if_neg hadd.1, hadd.2]; omega
          rw [hpu, hpw, hpuw, hs]
          omega
      · have ha' : v.ord u < 0 := lt_of_not_ge ha
        by_cases hb : 0 ≤ v.ord w
        · have hadd := v.ord_add_eq_left hu hw (by omega)
          have hs : v.pole (u + w) = -v.ord u := by
            unfold pole; rw [if_neg hadd.1, hadd.2]; omega
          rw [hpu, hpw, hpuw, hs]
          omega
        · have hb' : v.ord w < 0 := lt_of_not_ge hb
          have hs : v.pole (u + w) ≤ max (-v.ord u) (-v.ord w) := by
            refine v.pole_le_of_leOrd (by omega) ?_
            exact v.leOrd_add
              (v.leOrd_of_le (by omega) (Or.inr le_rfl))
              (v.leOrd_of_le (by omega) (Or.inr le_rfl))
          rw [hpu, hpw, hpuw]
          omega

end ValOrd

section LocalEllipticIdentities

variable {Ω K : Type*} [Field Ω] [Field K] [Algebra Ω K]
variable (E : WeierstrassCurve.Affine Ω)

def Phi2 (W : WeierstrassCurve.Affine K) (x : K) : K :=
  x ^ 4 - W.b₄ * x ^ 2 - 2 * W.b₆ * x - W.b₈

def Psi2 (W : WeierstrassCurve.Affine K) (x : K) : K :=
  4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆

def C1 (W : WeierstrassCurve.Affine K) (x₁ x₂ : K) : K :=
  2 * x₁ * x₂ * (x₁ + x₂) + W.b₂ * x₁ * x₂ + W.b₄ * (x₁ + x₂) + W.b₆

def C2 (W : WeierstrassCurve.Affine K) (x₁ x₂ : K) : K :=
  x₁ ^ 2 * x₂ ^ 2 - W.b₄ * x₁ * x₂ - W.b₆ * (x₁ + x₂) - W.b₈

def Fd (W : WeierstrassCurve.Affine K) (x : K) : K :=
  -48 * x ^ 2 - 8 * W.b₂ * x + (W.b₂ ^ 2 - 32 * W.b₄)

def Gd (W : WeierstrassCurve.Affine K) (x : K) : K :=
  12 * x ^ 3 - W.b₂ * x ^ 2 - 10 * W.b₄ * x + (W.b₂ * W.b₄ - 27 * W.b₆)

lemma bezout_doubling (W : WeierstrassCurve.Affine K) (x : K) :
    Fd W x * Phi2 W x + Gd W x * Psi2 W x = W.Δ := by
  unfold Fd Gd Phi2 Psi2 WeierstrassCurve.Δ WeierstrassCurve.b₂ WeierstrassCurve.b₄
    WeierstrassCurve.b₆ WeierstrassCurve.b₈
  ring

lemma bezout_add_sub (W : WeierstrassCurve.Affine K) (x₁ x₂ : K) :
    Fd W x₁ * C2 W x₁ x₂ + Gd W x₁ * C1 W x₁ x₂ -
      (x₂ - x₁) * (Fd W x₁ * (x₁ ^ 2 * (x₂ + x₁) - W.b₄ * x₁ - W.b₆) +
        Gd W x₁ * (2 * x₁ * (x₂ + 2 * x₁) + W.b₂ * x₁ + W.b₄)) = W.Δ := by
  have h1 : C1 W x₁ x₂ = Psi2 W x₁ + (x₂ - x₁) * (2 * x₁ * (x₂ + 2 * x₁) + W.b₂ * x₁ + W.b₄) := by
    unfold C1 Psi2; ring
  have h2 : C2 W x₁ x₂ = Phi2 W x₁ + (x₂ - x₁) * (x₁ ^ 2 * (x₂ + x₁) - W.b₄ * x₁ - W.b₆) := by
    unfold C2 Phi2; ring
  rw [h1, h2]
  linear_combination bezout_doubling W x₁

lemma psi2_eq_sq (W : WeierstrassCurve.Affine K) {x y : K} (h : W.Equation x y) :
    Psi2 W x = (y - W.negY x y) ^ 2 := by
  rw [WeierstrassCurve.Affine.equation_iff] at h
  unfold Psi2 WeierstrassCurve.Affine.negY WeierstrassCurve.b₂ WeierstrassCurve.b₄ WeierstrassCurve.b₆
  linear_combination -4 * h

lemma doubling_x_formula [DecidableEq K] (W : WeierstrassCurve.Affine K)
    {x y : K} (h : W.Equation x y) (hy : y ≠ W.negY x y) :
    Psi2 W x * W.addX x x (W.slope x x y y) = Phi2 W x := by
  rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hy, psi2_eq_sq W h]
  have hne : y - W.negY x y ≠ 0 := sub_ne_zero.mpr hy
  unfold WeierstrassCurve.Affine.negY at hne
  unfold WeierstrassCurve.Affine.addX Phi2 WeierstrassCurve.Affine.negY
    WeierstrassCurve.b₄ WeierstrassCurve.b₆ WeierstrassCurve.b₈
  rw [WeierstrassCurve.Affine.equation_iff] at h
  field_simp [hne]
  linear_combination -(8 * x + W.a₁ ^ 2 + 4 * W.a₂) * h

lemma add_sub_sum_prod [DecidableEq K] (W : WeierstrassCurve.Affine K)
    {x₁ y₁ x₂ y₂ : K} (h₁ : W.Equation x₁ y₁) (h₂ : W.Equation x₂ y₂) (hx : x₁ ≠ x₂) :
    (x₁ - x₂) ^ 2 * (W.addX x₁ x₂ (W.slope x₁ x₂ y₁ y₂) +
      W.addX x₁ x₂ (W.slope x₁ x₂ y₁ (W.negY x₂ y₂))) = C1 W x₁ x₂ ∧
    (x₁ - x₂) ^ 2 * (W.addX x₁ x₂ (W.slope x₁ x₂ y₁ y₂) *
      W.addX x₁ x₂ (W.slope x₁ x₂ y₁ (W.negY x₂ y₂))) = C2 W x₁ x₂ := by
  rw [WeierstrassCurve.Affine.slope_of_X_ne hx, WeierstrassCurve.Affine.slope_of_X_ne hx]
  have hne : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
  rw [WeierstrassCurve.Affine.equation_iff] at h₁ h₂
  constructor
  · unfold WeierstrassCurve.Affine.addX C1 WeierstrassCurve.Affine.negY
      WeierstrassCurve.b₂ WeierstrassCurve.b₄ WeierstrassCurve.b₆
    field_simp [hne]
    linear_combination 2 * h₁ + 2 * h₂
  · set P := (x₁ ^ 3 + W.a₂ * x₁ ^ 2 + W.a₄ * x₁ + W.a₆) +
      (x₂ ^ 3 + W.a₂ * x₂ ^ 2 + W.a₄ * x₂ + W.a₆) - (x₁ + x₂ + W.a₂) * (x₁ - x₂) ^ 2
    set Q := y₁ * (W.a₁ * x₂ + W.a₃) + y₂ * (W.a₁ * x₁ + W.a₃) + 2 * y₁ * y₂
    set R := (W.a₁ * x₁ + W.a₃) * (W.a₁ * x₂ + W.a₃)
    have hN1 : (x₁ - x₂) ^ 2 * W.addX x₁ x₂ ((y₁ - y₂) / (x₁ - x₂)) = P - Q := by
      unfold WeierstrassCurve.Affine.addX
      field_simp [hne]
      linear_combination h₁ + h₂
    have hN2 : (x₁ - x₂) ^ 2 * W.addX x₁ x₂ ((y₁ - W.negY x₂ y₂) / (x₁ - x₂)) = P + R + Q := by
      unfold WeierstrassCurve.Affine.addX WeierstrassCurve.Affine.negY
      field_simp [hne]
      linear_combination h₁ + h₂
    have hQ : Q * (Q + R) =
        (x₁ ^ 3 + W.a₂ * x₁ ^ 2 + W.a₄ * x₁ + W.a₆) * (W.a₁ * x₂ + W.a₃) ^ 2 +
        (x₂ ^ 3 + W.a₂ * x₂ ^ 2 + W.a₄ * x₂ + W.a₆) * (W.a₁ * x₁ + W.a₃) ^ 2 +
        4 * (x₁ ^ 3 + W.a₂ * x₁ ^ 2 + W.a₄ * x₁ + W.a₆) * (x₂ ^ 3 + W.a₂ * x₂ ^ 2 + W.a₄ * x₂ + W.a₆) := by
      have h1' : y₁ ^ 2 = (x₁ ^ 3 + W.a₂ * x₁ ^ 2 + W.a₄ * x₁ + W.a₆) - (W.a₁ * x₁ + W.a₃) * y₁ := by
        linear_combination h₁
      have h2' : y₂ ^ 2 = (x₂ ^ 3 + W.a₂ * x₂ ^ 2 + W.a₄ * x₂ + W.a₆) - (W.a₁ * x₂ + W.a₃) * y₂ := by
        linear_combination h₂
      calc Q * (Q + R)
          = (W.a₁ * x₂ + W.a₃) ^ 2 * y₁ ^ 2 + (W.a₁ * x₁ + W.a₃) ^ 2 * y₂ ^ 2 +
            4 * y₁ ^ 2 * y₂ ^ 2 +
            (W.a₁ * x₁ + W.a₃) * (W.a₁ * x₂ + W.a₃) ^ 2 * y₁ +
            (W.a₁ * x₁ + W.a₃) ^ 2 * (W.a₁ * x₂ + W.a₃) * y₂ +
            4 * (W.a₁ * x₂ + W.a₃) * y₁ ^ 2 * y₂ +
            4 * (W.a₁ * x₁ + W.a₃) * y₁ * y₂ ^ 2 +
            4 * (W.a₁ * x₁ + W.a₃) * (W.a₁ * x₂ + W.a₃) * y₁ * y₂ := by ring
        _ = _ := by rw [h1', h2']; ring
    have hprod : (P - Q) * (P + R + Q) = (x₁ - x₂) ^ 2 * C2 W x₁ x₂ := by
      calc (P - Q) * (P + R + Q)
          = P * (P + R) - Q * (Q + R) := by ring
        _ = (x₁ - x₂) ^ 2 * C2 W x₁ x₂ := by
            rw [hQ]; unfold C2 WeierstrassCurve.b₄ WeierstrassCurve.b₆ WeierstrassCurve.b₈; ring
    have hmul : (x₁ - x₂) ^ 2 * ((x₁ - x₂) ^ 2 * (W.addX x₁ x₂ ((y₁ - y₂) / (x₁ - x₂)) *
        W.addX x₁ x₂ ((y₁ - W.negY x₂ y₂) / (x₁ - x₂)))) = (x₁ - x₂) ^ 2 * C2 W x₁ x₂ := by
      calc _ = ((x₁ - x₂) ^ 2 * W.addX x₁ x₂ ((y₁ - y₂) / (x₁ - x₂))) *
            ((x₁ - x₂) ^ 2 * W.addX x₁ x₂ ((y₁ - W.negY x₂ y₂) / (x₁ - x₂))) := by ring
        _ = (P - Q) * (P + R + Q) := by rw [hN1, hN2]
        _ = (x₁ - x₂) ^ 2 * C2 W x₁ x₂ := hprod
    exact mul_left_cancel₀ (pow_ne_zero 2 hne) hmul

lemma addX_sub_numerator [DecidableEq K] (W : WeierstrassCurve.Affine K)
    {x₁ y₁ x₂ y₂ : K} (h₁ : W.Equation x₁ y₁) (h₂ : W.Equation x₂ y₂) (hx : x₁ ≠ x₂) :
    (x₁ - x₂) ^ 2 * W.addX x₁ x₂ (W.slope x₁ x₂ y₁ (W.negY x₂ y₂)) =
      x₁ ^ 2 * x₂ + (2 * y₁ * y₂ + W.a₁ * x₂ * y₁ + W.a₃ * y₁ +
        W.a₁ * x₁ * y₂ + W.a₃ * y₂ +
        (W.a₁ ^ 2 + 2 * W.a₂) * x₁ * x₂ +
        W.a₁ * W.a₃ * (x₁ + x₂) +
        W.a₄ * (x₁ + x₂) + W.a₃ ^ 2 + 2 * W.a₆ + x₁ * x₂ ^ 2) := by
  rw [WeierstrassCurve.Affine.slope_of_X_ne hx]
  have hne : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
  rw [WeierstrassCurve.Affine.equation_iff] at h₁ h₂
  unfold WeierstrassCurve.Affine.addX WeierstrassCurve.Affine.negY
  field_simp [hne]
  linear_combination h₁ + h₂

lemma baseChange_b₂_eq : (E.baseChange K).b₂ = algebraMap Ω K E.b₂ := by
  unfold WeierstrassCurve.b₂
  simp only [map_add, map_mul, map_pow, map_ofNat]
  rfl

lemma baseChange_b₄_eq : (E.baseChange K).b₄ = algebraMap Ω K E.b₄ := by
  unfold WeierstrassCurve.b₄
  simp only [map_add, map_mul, map_ofNat]
  rfl

lemma baseChange_b₆_eq : (E.baseChange K).b₆ = algebraMap Ω K E.b₆ := by
  unfold WeierstrassCurve.b₆
  simp only [map_add, map_mul, map_pow, map_ofNat]
  rfl

lemma baseChange_b₈_eq : (E.baseChange K).b₈ = algebraMap Ω K E.b₈ := by
  unfold WeierstrassCurve.b₈
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat]
  rfl

lemma baseChange_Δ_eq : (E.baseChange K).Δ = algebraMap Ω K E.Δ := by
  unfold WeierstrassCurve.Δ
  rw [baseChange_b₂_eq, baseChange_b₄_eq, baseChange_b₆_eq, baseChange_b₈_eq]
  simp only [map_add, map_sub, map_neg, map_mul, map_pow, map_ofNat]

lemma leOrd_b₂ (v : ValOrd Ω K) : v.leOrd 0 (E.baseChange K).b₂ := by
  rw [baseChange_b₂_eq]; exact v.leOrd_base _

lemma leOrd_b₄ (v : ValOrd Ω K) : v.leOrd 0 (E.baseChange K).b₄ := by
  rw [baseChange_b₄_eq]; exact v.leOrd_base _

lemma leOrd_b₆ (v : ValOrd Ω K) : v.leOrd 0 (E.baseChange K).b₆ := by
  rw [baseChange_b₆_eq]; exact v.leOrd_base _

lemma leOrd_b₈ (v : ValOrd Ω K) : v.leOrd 0 (E.baseChange K).b₈ := by
  rw [baseChange_b₈_eq]; exact v.leOrd_base _

lemma ord_baseChange_Δ [E.IsElliptic] (v : ValOrd Ω K) :
    (E.baseChange K).Δ ≠ 0 ∧ v.ord (E.baseChange K).Δ = 0 := by
  have hΔ : E.Δ ≠ 0 := E.isUnit_Δ.ne_zero
  rw [baseChange_Δ_eq]
  exact ⟨(map_ne_zero_iff (algebraMap Ω K) (RingHom.injective _)).mpr hΔ, v.ord_base hΔ⟩

lemma leOrd_Phi2 (v : ValOrd Ω K) (x : K) :
    v.leOrd (-4 * v.pole x) (Phi2 (E.baseChange K) x) := by
  have hp : 0 ≤ v.pole x := v.pole_nonneg x
  have hx : v.leOrd (-v.pole x) x := v.leOrd_neg_pole x
  unfold Phi2
  have h4 : v.leOrd (-4 * v.pole x) (x ^ 4) :=
    v.leOrd_of_le (by simp only [Nat.cast_ofNat]; omega) (v.leOrd_pow hx 4)
  have h2 : v.leOrd (-4 * v.pole x) ((E.baseChange K).b₄ * x ^ 2) :=
    v.leOrd_of_le (by simp only [Nat.cast_ofNat]; omega)
      (v.leOrd_mul (leOrd_b₄ E v) (v.leOrd_pow hx 2))
  have h1 : v.leOrd (-4 * v.pole x) (2 * (E.baseChange K).b₆ * x) :=
    v.leOrd_of_le (by omega)
      (v.leOrd_mul (v.leOrd_mul (v.leOrd_natCast 2) (leOrd_b₆ E v)) hx)
  have h0 : v.leOrd (-4 * v.pole x) (E.baseChange K).b₈ :=
    v.leOrd_of_le (by omega) (leOrd_b₈ E v)
  exact v.leOrd_sub (v.leOrd_sub (v.leOrd_sub h4 h2) h1) h0

lemma leOrd_Psi2 (v : ValOrd Ω K) (x : K) :
    v.leOrd (-4 * v.pole x) (Psi2 (E.baseChange K) x) := by
  have hp : 0 ≤ v.pole x := v.pole_nonneg x
  have hx : v.leOrd (-v.pole x) x := v.leOrd_neg_pole x
  unfold Psi2
  have h3 : v.leOrd (-4 * v.pole x) (4 * x ^ 3) :=
    v.leOrd_of_le (by simp only [Nat.cast_ofNat]; omega)
      (v.leOrd_mul (v.leOrd_natCast 4) (v.leOrd_pow hx 3))
  have h2 : v.leOrd (-4 * v.pole x) ((E.baseChange K).b₂ * x ^ 2) :=
    v.leOrd_of_le (by simp only [Nat.cast_ofNat]; omega)
      (v.leOrd_mul (leOrd_b₂ E v) (v.leOrd_pow hx 2))
  have h1 : v.leOrd (-4 * v.pole x) (2 * (E.baseChange K).b₄ * x) :=
    v.leOrd_of_le (by omega)
      (v.leOrd_mul (v.leOrd_mul (v.leOrd_natCast 2) (leOrd_b₄ E v)) hx)
  have h0 : v.leOrd (-4 * v.pole x) (E.baseChange K).b₆ :=
    v.leOrd_of_le (by omega) (leOrd_b₆ E v)
  exact v.leOrd_add (v.leOrd_add (v.leOrd_add h3 h2) h1) h0

lemma leOrd_C1 (v : ValOrd Ω K) (x₁ x₂ : K) :
    v.leOrd (-2 * v.pole x₁ - 2 * v.pole x₂) (C1 (E.baseChange K) x₁ x₂) := by
  have hp₁ : 0 ≤ v.pole x₁ := v.pole_nonneg x₁
  have hp₂ : 0 ≤ v.pole x₂ := v.pole_nonneg x₂
  have hx₁ : v.leOrd (-v.pole x₁) x₁ := v.leOrd_neg_pole x₁
  have hx₂ : v.leOrd (-v.pole x₂) x₂ := v.leOrd_neg_pole x₂
  unfold C1
  have hsum : v.leOrd (-v.pole x₁ - v.pole x₂) (x₁ + x₂) :=
    v.leOrd_add (v.leOrd_of_le (by omega) hx₁) (v.leOrd_of_le (by omega) hx₂)
  have hmul : v.leOrd (-v.pole x₁ - v.pole x₂) (x₁ * x₂) :=
    v.leOrd_of_le (by omega) (v.leOrd_mul hx₁ hx₂)
  have ht1 : v.leOrd (-2 * v.pole x₁ - 2 * v.pole x₂) (2 * x₁ * x₂ * (x₁ + x₂)) := by
    have h2m : v.leOrd (-v.pole x₁ - v.pole x₂) (2 * x₁ * x₂) := by
      have := v.leOrd_mul (v.leOrd_natCast 2) hmul
      simpa only [zero_add, Nat.cast_ofNat, ← mul_assoc] using this
    exact v.leOrd_of_le (by omega) (v.leOrd_mul h2m hsum)
  have ht2 : v.leOrd (-2 * v.pole x₁ - 2 * v.pole x₂) ((E.baseChange K).b₂ * x₁ * x₂) := by
    have h2' : v.leOrd (-v.pole x₁ - v.pole x₂) ((E.baseChange K).b₂ * x₁ * x₂) := by
      have := v.leOrd_mul (leOrd_b₂ E v) hmul
      simpa only [zero_add, ← mul_assoc] using this
    exact v.leOrd_of_le (by omega) h2'
  have ht3 : v.leOrd (-2 * v.pole x₁ - 2 * v.pole x₂) ((E.baseChange K).b₄ * (x₁ + x₂)) :=
    v.leOrd_of_le (by omega) (v.leOrd_mul (leOrd_b₄ E v) hsum)
  have ht4 : v.leOrd (-2 * v.pole x₁ - 2 * v.pole x₂) (E.baseChange K).b₆ :=
    v.leOrd_of_le (by omega) (leOrd_b₆ E v)
  exact v.leOrd_add (v.leOrd_add (v.leOrd_add ht1 ht2) ht3) ht4

lemma leOrd_C2 (v : ValOrd Ω K) (x₁ x₂ : K) :
    v.leOrd (-2 * v.pole x₁ - 2 * v.pole x₂) (C2 (E.baseChange K) x₁ x₂) := by
  have hp₁ : 0 ≤ v.pole x₁ := v.pole_nonneg x₁
  have hp₂ : 0 ≤ v.pole x₂ := v.pole_nonneg x₂
  have hx₁ : v.leOrd (-v.pole x₁) x₁ := v.leOrd_neg_pole x₁
  have hx₂ : v.leOrd (-v.pole x₂) x₂ := v.leOrd_neg_pole x₂
  unfold C2
  have hsum : v.leOrd (-v.pole x₁ - v.pole x₂) (x₁ + x₂) :=
    v.leOrd_add (v.leOrd_of_le (by omega) hx₁) (v.leOrd_of_le (by omega) hx₂)
  have hmul : v.leOrd (-v.pole x₁ - v.pole x₂) (x₁ * x₂) :=
    v.leOrd_of_le (by omega) (v.leOrd_mul hx₁ hx₂)
  have ht1 : v.leOrd (-2 * v.pole x₁ - 2 * v.pole x₂) (x₁ ^ 2 * x₂ ^ 2) :=
    v.leOrd_of_le (by simp only [Nat.cast_ofNat]; omega)
      (v.leOrd_mul (v.leOrd_pow hx₁ 2) (v.leOrd_pow hx₂ 2))
  have ht2 : v.leOrd (-2 * v.pole x₁ - 2 * v.pole x₂) ((E.baseChange K).b₄ * x₁ * x₂) := by
    have h2' : v.leOrd (-v.pole x₁ - v.pole x₂) ((E.baseChange K).b₄ * x₁ * x₂) := by
      have := v.leOrd_mul (leOrd_b₄ E v) hmul
      simpa only [zero_add, ← mul_assoc] using this
    exact v.leOrd_of_le (by omega) h2'
  have ht3 : v.leOrd (-2 * v.pole x₁ - 2 * v.pole x₂) ((E.baseChange K).b₆ * (x₁ + x₂)) :=
    v.leOrd_of_le (by omega) (v.leOrd_mul (leOrd_b₆ E v) hsum)
  have ht4 : v.leOrd (-2 * v.pole x₁ - 2 * v.pole x₂) (E.baseChange K).b₈ :=
    v.leOrd_of_le (by omega) (leOrd_b₈ E v)
  exact v.leOrd_sub (v.leOrd_sub (v.leOrd_sub ht1 ht2) ht3) ht4

lemma leOrd_Fd (v : ValOrd Ω K) {x : K} (hx : v.leOrd 0 x) :
    v.leOrd 0 (Fd (E.baseChange K) x) := by
  unfold Fd
  have h1 : v.leOrd 0 (-48 * x ^ 2) := by
    simpa using v.leOrd_mul (v.leOrd_intCast (-48)) (v.leOrd_pow hx 2)
  have h2 : v.leOrd 0 (8 * (E.baseChange K).b₂ * x) := by
    have h82 := v.leOrd_mul (v.leOrd_natCast 8) (leOrd_b₂ E v)
    simpa using v.leOrd_mul h82 hx
  have h3 : v.leOrd 0 ((E.baseChange K).b₂ ^ 2 - 32 * (E.baseChange K).b₄) :=
    v.leOrd_sub (by simpa using v.leOrd_pow (leOrd_b₂ E v) 2)
      (by simpa using v.leOrd_mul (v.leOrd_natCast 32) (leOrd_b₄ E v))
  exact v.leOrd_add (v.leOrd_sub h1 h2) h3

lemma leOrd_Gd (v : ValOrd Ω K) {x : K} (hx : v.leOrd 0 x) :
    v.leOrd 0 (Gd (E.baseChange K) x) := by
  unfold Gd
  have h1 : v.leOrd 0 (12 * x ^ 3) := by
    simpa using v.leOrd_mul (v.leOrd_natCast 12) (v.leOrd_pow hx 3)
  have h2 : v.leOrd 0 ((E.baseChange K).b₂ * x ^ 2) := by
    simpa using v.leOrd_mul (leOrd_b₂ E v) (v.leOrd_pow hx 2)
  have h3 : v.leOrd 0 (10 * (E.baseChange K).b₄ * x) := by
    have h104 := v.leOrd_mul (v.leOrd_natCast 10) (leOrd_b₄ E v)
    simpa using v.leOrd_mul h104 hx
  have h4 : v.leOrd 0 ((E.baseChange K).b₂ * (E.baseChange K).b₄ - 27 * (E.baseChange K).b₆) :=
    v.leOrd_sub (by simpa using v.leOrd_mul (leOrd_b₂ E v) (leOrd_b₄ E v))
      (by simpa using v.leOrd_mul (v.leOrd_natCast 27) (leOrd_b₆ E v))
  exact v.leOrd_add (v.leOrd_sub (v.leOrd_sub h1 h2) h3) h4

lemma local_doubling_pole [E.IsElliptic] [DecidableEq K] (v : ValOrd Ω K)
    {x y : K} (h : (E.baseChange K).Equation x y) (hy : y ≠ (E.baseChange K).negY x y) :
    v.pole ((E.baseChange K).addX x x ((E.baseChange K).slope x x y y)) =
      v.ord (Psi2 (E.baseChange K) x) + 4 * v.pole x := by
  set W := E.baseChange K
  set x₂ := W.addX x x (W.slope x x y y)
  set d := Psi2 W x
  set p := v.pole x
  have hd : d ≠ 0 := by
    rw [show d = (y - W.negY x y) ^ 2 from psi2_eq_sq W h]
    exact pow_ne_zero 2 (sub_ne_zero.mpr hy)
  have hmul : Phi2 W x = d * x₂ := (doubling_x_formula W h hy).symm
  have hd_ge : -4 * p ≤ v.ord d := by
    rcases leOrd_Psi2 E v x with h0 | hle
    · exact absurd h0 hd
    · exact hle
  have hB_nonneg : 0 ≤ v.ord d + 4 * p := by omega
  refine le_antisymm ?_ ?_
  · refine v.pole_le_of_leOrd hB_nonneg ?_
    refine v.leOrd_div_of_mul hd hmul ?_
    have hle := leOrd_Phi2 E v x
    simpa [show v.ord d + -(v.ord d + 4 * p) = -4 * p by ring] using hle
  · by_contra hlt
    have hlt' : v.pole x₂ + 1 ≤ v.ord d + 4 * p := by omega
    have hPhi : v.leOrd (-4 * p + 1) (Phi2 W x) :=
      v.leOrd_of_le (by omega) (v.leOrd_mul_of_div hd hmul (v.leOrd_neg_pole x₂))
    have hPsi : v.leOrd (-4 * p + 1) d := Or.inr (by
      have := v.pole_nonneg x₂; omega)
    by_cases hp0 : p = 0
    · have hx0 : v.leOrd 0 x := by
        have := v.leOrd_neg_pole x
        change v.leOrd (-p) x at this
        simpa [hp0] using this
      rw [hp0] at hPhi hPsi; simp only [mul_zero, neg_zero, zero_add] at hPhi hPsi
      have hΔ1 : v.leOrd 1 W.Δ := by
        rw [← bezout_doubling W x]
        exact v.leOrd_add
          (by simpa [zero_add] using v.leOrd_mul (leOrd_Fd E v hx0) hPhi)
          (by simpa [zero_add] using v.leOrd_mul (leOrd_Gd E v hx0) hPsi)
      obtain ⟨hΔ0, hΔord⟩ := ord_baseChange_Δ E v
      exact v.not_leOrd_of_lt hΔ0 (by omega) hΔ1
    · have hp_pos : 0 < p := lt_of_le_of_ne (v.pole_nonneg x) (Ne.symm hp0)
      have hx0 : x ≠ 0 := by intro h0; subst h0; exact hp0 v.pole_zero
      have hordx : v.ord x = -p := by
        have : p = max 0 (-v.ord x) := if_neg hx0
        omega
      have hx4_ne : x ^ 4 ≠ 0 := pow_ne_zero 4 hx0
      have hx4_ord : v.ord (x ^ 4) = -4 * p := by rw [v.ord_pow hx0 4, hordx]; ring
      have hrest : v.leOrd (-4 * p + 1) (-(W.b₄ * x ^ 2) - 2 * W.b₆ * x - W.b₈) := by
        have hx : v.leOrd (-p) x := v.leOrd_neg_pole x
        have h2 : v.leOrd (-4 * p + 1) (-(W.b₄ * x ^ 2)) :=
          v.leOrd_neg (v.leOrd_of_le (by simp only [Nat.cast_ofNat]; omega)
            (v.leOrd_mul (leOrd_b₄ E v) (v.leOrd_pow hx 2)))
        have h1 : v.leOrd (-4 * p + 1) (2 * W.b₆ * x) :=
          v.leOrd_of_le (by omega)
            (v.leOrd_mul (v.leOrd_mul (v.leOrd_natCast 2) (leOrd_b₆ E v)) hx)
        have h0 : v.leOrd (-4 * p + 1) W.b₈ :=
          v.leOrd_of_le (by omega) (leOrd_b₈ E v)
        exact v.leOrd_sub (v.leOrd_sub h2 h1) h0
      have hPhi_eq : Phi2 W x = x ^ 4 + (-(W.b₄ * x ^ 2) - 2 * W.b₆ * x - W.b₈) := by
        unfold Phi2; ring
      have hord_Phi := v.ord_add_eq_of_leOrd hx4_ne (by simpa [hx4_ord] using hrest)
      rw [← hPhi_eq] at hord_Phi
      exact v.not_leOrd_of_lt hord_Phi.1 (by omega) hPhi

lemma local_add_sub_pole [E.IsElliptic] [DecidableEq K] (v : ValOrd Ω K)
    {x₁ y₁ x₂ y₂ : K} (h₁ : (E.baseChange K).Equation x₁ y₁)
    (h₂ : (E.baseChange K).Equation x₂ y₂) (hx : x₁ ≠ x₂) :
    v.pole ((E.baseChange K).addX x₁ x₂ ((E.baseChange K).slope x₁ x₂ y₁ y₂)) +
      v.pole ((E.baseChange K).addX x₁ x₂ ((E.baseChange K).slope x₁ x₂ y₁ ((E.baseChange K).negY x₂ y₂))) =
      2 * v.ord (x₁ - x₂) + 2 * v.pole x₁ + 2 * v.pole x₂ := by
  set W := E.baseChange K
  set x₃ := W.addX x₁ x₂ (W.slope x₁ x₂ y₁ y₂)
  set x₄ := W.addX x₁ x₂ (W.slope x₁ x₂ y₁ (W.negY x₂ y₂))
  set d := (x₁ - x₂) ^ 2
  set p₁ := v.pole x₁
  set p₂ := v.pole x₂
  have hne : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
  have hd : d ≠ 0 := pow_ne_zero 2 hne
  have hord_d : v.ord d = 2 * v.ord (x₁ - x₂) := by
    simpa only [Nat.cast_ofNat] using v.ord_pow hne 2
  obtain ⟨hsum, hprod⟩ := add_sub_sum_prod W h₁ h₂ hx
  rw [v.newton_pair x₃ x₄]
  have hp₁ : 0 ≤ p₁ := v.pole_nonneg x₁
  have hp₂ : 0 ≤ p₂ := v.pole_nonneg x₂
  have hd_ge : -2 * p₁ - 2 * p₂ ≤ v.ord d := by
    have hsub : v.leOrd (-p₁ - p₂) (x₁ - x₂) :=
      v.leOrd_sub (v.leOrd_of_le (by omega) (v.leOrd_neg_pole x₁))
        (v.leOrd_of_le (by omega) (v.leOrd_neg_pole x₂))
    have hsq := v.leOrd_pow hsub 2
    rcases hsq with h0 | hle
    · exact absurd h0 hd
    · simp only [Nat.cast_ofNat] at hle; change 2 * (-p₁ - p₂) ≤ v.ord d at hle; omega
  have hB_nonneg : 0 ≤ v.ord d + 2 * p₁ + 2 * p₂ := by omega
  rw [← hord_d]
  refine le_antisymm ?_ ?_
  · refine max_le ?_ ?_
    · refine v.pole_le_of_leOrd hB_nonneg ?_
      refine v.leOrd_div_of_mul hd hsum.symm ?_
      have hc1 : v.leOrd (-2 * p₁ - 2 * p₂) (C1 W x₁ x₂) := leOrd_C1 E v x₁ x₂
      exact v.leOrd_of_le (by omega) hc1
    · refine v.pole_le_of_leOrd hB_nonneg ?_
      refine v.leOrd_div_of_mul hd hprod.symm ?_
      have hc2 : v.leOrd (-2 * p₁ - 2 * p₂) (C2 W x₁ x₂) := leOrd_C2 E v x₁ x₂
      exact v.leOrd_of_le (by omega) hc2
  · by_contra hlt
    set M := max (v.pole (x₃ + x₄)) (v.pole (x₃ * x₄))
    have hlt' : M < v.ord d + 2 * p₁ + 2 * p₂ := lt_of_not_ge hlt
    have hM0 : 0 ≤ M := le_trans (v.pole_nonneg _) (le_max_left _ _)
    have hM1 : v.pole (x₃ + x₄) ≤ M := le_max_left _ _
    have hM2 : v.pole (x₃ * x₄) ≤ M := le_max_right _ _
    have hC1 : v.leOrd (-2 * p₁ - 2 * p₂ + 1) (C1 W x₁ x₂) :=
      v.leOrd_of_le (by omega)
        (v.leOrd_mul_of_div hd hsum.symm (v.leOrd_of_le (m₁ := -M) (by omega) (v.leOrd_neg_pole (x₃ + x₄))))
    have hC2 : v.leOrd (-2 * p₁ - 2 * p₂ + 1) (C2 W x₁ x₂) :=
      v.leOrd_of_le (by omega)
        (v.leOrd_mul_of_div hd hprod.symm (v.leOrd_of_le (m₁ := -M) (by omega) (v.leOrd_neg_pole (x₃ * x₄))))
    have hd1 : -2 * p₁ - 2 * p₂ + 1 ≤ v.ord d := by omega
    by_cases hp1_0 : p₁ = 0
    · by_cases hp2_0 : p₂ = 0
      · have hx1_0 : v.leOrd 0 x₁ := by
          have := v.leOrd_neg_pole x₁; change v.leOrd (-p₁) x₁ at this; simpa [hp1_0] using this
        have hx2_0 : v.leOrd 0 x₂ := by
          have := v.leOrd_neg_pole x₂; change v.leOrd (-p₂) x₂ at this; simpa [hp2_0] using this
        rw [hp1_0, hp2_0] at hC1 hC2 hd1
        simp only [mul_zero, neg_zero, sub_zero, zero_add] at hC1 hC2 hd1
        have hsub1 : v.leOrd 1 (x₂ - x₁) := by
          have : 1 ≤ v.ord (x₁ - x₂) := by omega
          right; rw [show x₂ - x₁ = -(x₁ - x₂) by ring, v.ord_neg]; exact this
        have hA : v.leOrd 0 (x₁ ^ 2 * (x₂ + x₁) - W.b₄ * x₁ - W.b₆) :=
          v.leOrd_sub (v.leOrd_sub
            (by simpa using v.leOrd_mul (v.leOrd_pow hx1_0 2) (v.leOrd_add hx2_0 hx1_0))
            (by simpa using v.leOrd_mul (leOrd_b₄ E v) hx1_0))
            (leOrd_b₆ E v)
        have hB : v.leOrd 0 (2 * x₁ * (x₂ + 2 * x₁) + W.b₂ * x₁ + W.b₄) :=
          v.leOrd_add (v.leOrd_add
            (by
              have h2x1 : v.leOrd 0 (2 * x₁) := by simpa using v.leOrd_mul (v.leOrd_natCast 2) hx1_0
              simpa using v.leOrd_mul h2x1 (v.leOrd_add hx2_0 h2x1))
            (by simpa using v.leOrd_mul (leOrd_b₂ E v) hx1_0))
            (leOrd_b₄ E v)
        have hH : v.leOrd 0 (Fd W x₁ * (x₁ ^ 2 * (x₂ + x₁) - W.b₄ * x₁ - W.b₆) +
            Gd W x₁ * (2 * x₁ * (x₂ + 2 * x₁) + W.b₂ * x₁ + W.b₄)) :=
          v.leOrd_add
            (by simpa using v.leOrd_mul (leOrd_Fd E v hx1_0) hA)
            (by simpa using v.leOrd_mul (leOrd_Gd E v hx1_0) hB)
        have hΔ1 : v.leOrd 1 W.Δ := by
          rw [← bezout_add_sub W x₁ x₂]
          exact v.leOrd_sub
            (v.leOrd_add
              (by simpa [zero_add] using v.leOrd_mul (leOrd_Fd E v hx1_0) hC2)
              (by simpa [zero_add] using v.leOrd_mul (leOrd_Gd E v hx1_0) hC1))
            (by simpa [add_zero] using v.leOrd_mul hsub1 hH)
        obtain ⟨hΔ0, hΔord⟩ := ord_baseChange_Δ E v
        exact v.not_leOrd_of_lt hΔ0 (by omega) hΔ1
      · have hp2_pos : 0 < p₂ := lt_of_le_of_ne hp₂ (Ne.symm hp2_0)
        have hx2_ne : x₂ ≠ 0 := by intro h0; subst h0; exact hp2_0 v.pole_zero
        have hord2 : v.ord x₂ = -p₂ := by
          have : p₂ = max 0 (-v.ord x₂) := if_neg hx2_ne; omega
        have hx1_ge : v.leOrd 0 x₁ := by
          have := v.leOrd_neg_pole x₁; change v.leOrd (-p₁) x₁ at this; simpa [hp1_0] using this
        have hsub_ord : v.ord (x₁ - x₂) = -p₂ := by
          have h1 : x₁ - x₂ = -x₂ + x₁ := by ring
          rw [h1]
          have h := v.ord_add_eq_of_leOrd (neg_ne_zero.mpr hx2_ne)
            (v.leOrd_of_le (by rw [v.ord_neg, hord2]; omega) hx1_ge)
          rw [h.2, v.ord_neg, hord2]
        omega
    · have hp1_pos : 0 < p₁ := lt_of_le_of_ne hp₁ (Ne.symm hp1_0)
      have hx1_ne : x₁ ≠ 0 := by intro h0; subst h0; exact hp1_0 v.pole_zero
      have hord1 : v.ord x₁ = -p₁ := by
        have : p₁ = max 0 (-v.ord x₁) := if_neg hx1_ne; omega
      by_cases hp2_0 : p₂ = 0
      · have hx2_ge : v.leOrd 0 x₂ := by
          have := v.leOrd_neg_pole x₂; change v.leOrd (-p₂) x₂ at this; simpa [hp2_0] using this
        have hsub_ord : v.ord (x₁ - x₂) = -p₁ := by
          have h1 : x₁ - x₂ = x₁ + (-x₂) := by ring
          rw [h1]
          have h := v.ord_add_eq_of_leOrd hx1_ne
            (v.leOrd_neg (v.leOrd_of_le (by rw [hord1]; omega) hx2_ge))
          rw [h.2, hord1]
        omega
      · have hp2_pos : 0 < p₂ := lt_of_le_of_ne hp₂ (Ne.symm hp2_0)
        have hx2_ne : x₂ ≠ 0 := by intro h0; subst h0; exact hp2_0 v.pole_zero
        have hord2 : v.ord x₂ = -p₂ := by
          have : p₂ = max 0 (-v.ord x₂) := if_neg hx2_ne; omega
        have hlead_ne : x₁ ^ 2 * x₂ ^ 2 ≠ 0 :=
          mul_ne_zero (pow_ne_zero 2 hx1_ne) (pow_ne_zero 2 hx2_ne)
        have hlead_ord : v.ord (x₁ ^ 2 * x₂ ^ 2) = -2 * p₁ - 2 * p₂ := by
          rw [v.ord_mul (pow_ne_zero 2 hx1_ne) (pow_ne_zero 2 hx2_ne),
            v.ord_pow hx1_ne 2, v.ord_pow hx2_ne 2, hord1, hord2]
          ring
        have hrest : v.leOrd (-2 * p₁ - 2 * p₂ + 1)
            (-(W.b₄ * x₁ * x₂) - W.b₆ * (x₁ + x₂) - W.b₈) := by
          have hx₁ : v.leOrd (-p₁) x₁ := v.leOrd_neg_pole x₁
          have hx₂ : v.leOrd (-p₂) x₂ := v.leOrd_neg_pole x₂
          have hsum' : v.leOrd (-p₁ - p₂) (x₁ + x₂) :=
            v.leOrd_add (v.leOrd_of_le (by omega) hx₁) (v.leOrd_of_le (by omega) hx₂)
          have hmul' : v.leOrd (-p₁ - p₂) (x₁ * x₂) :=
            v.leOrd_of_le (by omega) (v.leOrd_mul hx₁ hx₂)
          have ht2 : v.leOrd (-2 * p₁ - 2 * p₂ + 1) (-(W.b₄ * x₁ * x₂)) := by
            have h2' : v.leOrd (-p₁ - p₂) (W.b₄ * x₁ * x₂) := by
              have := v.leOrd_mul (leOrd_b₄ E v) hmul'
              simpa only [zero_add, ← mul_assoc] using this
            exact v.leOrd_neg (v.leOrd_of_le (by omega) h2')
          have ht3 : v.leOrd (-2 * p₁ - 2 * p₂ + 1) (W.b₆ * (x₁ + x₂)) :=
            v.leOrd_of_le (by omega) (v.leOrd_mul (leOrd_b₆ E v) hsum')
          have ht4 : v.leOrd (-2 * p₁ - 2 * p₂ + 1) W.b₈ :=
            v.leOrd_of_le (by omega) (leOrd_b₈ E v)
          exact v.leOrd_sub (v.leOrd_sub ht2 ht3) ht4
        have hC2_eq : C2 W x₁ x₂ = x₁ ^ 2 * x₂ ^ 2 +
            (-(W.b₄ * x₁ * x₂) - W.b₆ * (x₁ + x₂) - W.b₈) := by
          unfold C2; ring
        have hord_C2 := v.ord_add_eq_of_leOrd hlead_ne (by simpa [hlead_ord] using hrest)
        rw [← hC2_eq] at hord_C2
        exact v.not_leOrd_of_lt hord_C2.1 (by omega) hC2

end LocalEllipticIdentities

section GlobalHeight

variable {Ω : Type*} [Field Ω] [IsAlgClosed Ω]
variable (E : WeierstrassCurve.Affine Ω) [E.IsElliptic]

noncomputable def valInf : ValOrd Ω E.FunctionField where
  ord := ordInf E
  ord_zero := by unfold ordInf; simp
  ord_mul := fun hx hy ↦ ordInf_mul E hx hy
  ord_add_ge := fun hx hy hxy ↦ ordInf_add_ge E hx hy hxy
  ord_base := fun hc ↦ ordInf_algebraMap_base E hc

noncomputable def valFin (v : HeightOneSpectrum E.CoordinateRing) :
    ValOrd Ω E.FunctionField where
  ord := ordFin E v
  ord_zero := by unfold ordFin; simp
  ord_mul := fun hx hy ↦ ordFin_mul E v hx hy
  ord_add_ge := fun hx hy hxy ↦ ordFin_add_ge E v hx hy hxy
  ord_base := fun hc ↦ ordFin_algebraMap_base E v hc

lemma pole_fin_support_finite (u : E.FunctionField) :
    (Function.support fun v : HeightOneSpectrum E.CoordinateRing ↦ (valFin E v).pole u).Finite := by
  by_cases hu : u = 0
  · subst hu; simp [ValOrd.pole_zero]
  · refine (ordFin_support_finite E hu).subset fun v hv ↦ ?_
    simp only [Function.mem_support, ne_eq] at hv ⊢
    intro h0
    apply hv
    unfold ValOrd.pole
    rw [if_neg hu]
    change max 0 (-ordFin E v u) = 0
    rw [h0]; simp

noncomputable def poleDeg (u : E.FunctionField) : ℤ :=
  (∑ᶠ v : HeightOneSpectrum E.CoordinateRing, (valFin E v).pole u) + (valInf E).pole u

lemma poleDeg_nonneg (u : E.FunctionField) : 0 ≤ poleDeg E u :=
  add_nonneg (finsum_nonneg fun v ↦ (valFin E v).pole_nonneg u) ((valInf E).pole_nonneg u)

lemma poleDeg_base (c : Ω) : poleDeg E (algebraMap Ω E.FunctionField c) = 0 := by
  unfold poleDeg
  simp only [ValOrd.pole_base, finsum_zero, add_zero]

noncomputable def ptHInt : (E.baseChange E.FunctionField).Point → ℤ
  | .zero => 0
  | .some x _ _ => poleDeg E x

noncomputable def ptH (P : (E.baseChange E.FunctionField).Point) : ℕ :=
  (ptHInt E P).toNat

lemma ptHInt_nonneg (P : (E.baseChange E.FunctionField).Point) : 0 ≤ ptHInt E P := by
  cases P with
  | zero => exact le_rfl
  | some x y h => exact poleDeg_nonneg E x

lemma ptH_coe (P : (E.baseChange E.FunctionField).Point) :
    (ptH E P : ℤ) = ptHInt E P :=
  Int.toNat_of_nonneg (ptHInt_nonneg E P)

lemma ptHInt_zero : ptHInt E 0 = 0 := rfl

lemma ptHInt_neg (P : (E.baseChange E.FunctionField).Point) :
    ptHInt E (-P) = ptHInt E P := by
  cases P with
  | zero => change ptHInt E (-0) = ptHInt E 0; rw [neg_zero]
  | some x y h =>
    rw [WeierstrassCurve.Affine.Point.neg_some]
    rfl

lemma psi2_zero_mem_base {x : E.FunctionField}
    (h : Psi2 (E.baseChange E.FunctionField) x = 0) :
    ∃ r : Ω, x = algebraMap Ω E.FunctionField r := by
  let P : Polynomial Ω :=
    Polynomial.C 4 * Polynomial.X ^ 3 + Polynomial.C E.b₂ * Polynomial.X ^ 2 +
    Polynomial.C (2 * E.b₄) * Polynomial.X + Polynomial.C E.b₆
  have hP_ne : P ≠ 0 := by
    intro h0
    have hc0 : E.b₆ = 0 := by
      have := congrArg (fun q ↦ Polynomial.coeff q 0) h0
      simpa [P, Polynomial.coeff_X_pow] using this
    have hc1 : 2 * E.b₄ = 0 := by
      have := congrArg (fun q ↦ Polynomial.coeff q 1) h0
      simpa [P, Polynomial.coeff_X_pow] using this
    have hc2 : E.b₂ = 0 := by
      have := congrArg (fun q ↦ Polynomial.coeff q 2) h0
      simpa [P, Polynomial.coeff_X_pow] using this
    have hΔ0 : E.Δ = 0 := by
      unfold WeierstrassCurve.Δ
      have h8 : 8 * E.b₄ ^ 3 = (2 * E.b₄) ^ 3 := by ring
      rw [h8, hc0, hc1, hc2]
      ring
    exact E.isUnit_Δ.ne_zero hΔ0
  have haeval : Polynomial.aeval x P = 0 := by
    simpa [P, Psi2, baseChange_b₂_eq, baseChange_b₄_eq, baseChange_b₆_eq, map_mul, map_ofNat] using h
  have hsplit := IsAlgClosed.splits P
  have hprod := hsplit.eq_prod_roots
  have hlc : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP_ne
  have hev := congrArg (Polynomial.aeval x) hprod
  rw [haeval, map_mul, Polynomial.aeval_C, map_multiset_prod] at hev
  have hlcK : algebraMap Ω E.FunctionField P.leadingCoeff ≠ 0 :=
    (map_ne_zero_iff (algebraMap Ω E.FunctionField) (RingHom.injective _)).mpr hlc
  have hprod0 : (Multiset.map (Polynomial.aeval x)
      (Multiset.map (fun a : Ω ↦ Polynomial.X - Polynomial.C a) P.roots)).prod = 0 := by
    rcases mul_eq_zero.mp hev.symm with h1 | h2
    · exact absurd h1 hlcK
    · exact h2
  rw [Multiset.prod_eq_zero_iff] at hprod0
  simp only [Multiset.mem_map] at hprod0
  obtain ⟨_, ⟨r, _, rfl⟩, hr⟩ := hprod0
  simp only [map_sub, Polynomial.aeval_X, Polynomial.aeval_C, sub_eq_zero] at hr
  exact ⟨r, hr⟩

lemma ptHInt_add_self (P : (E.baseChange E.FunctionField).Point) :
    ptHInt E (P + P) = 4 * ptHInt E P := by
  classical
  cases P with
  | zero => change ptHInt E (0 + 0) = 4 * ptHInt E 0; rw [add_zero, ptHInt_zero]; ring
  | some x y h =>
    by_cases hy : y = (E.baseChange E.FunctionField).negY x y
    · rw [WeierstrassCurve.Affine.Point.add_of_Y_eq rfl hy]
      have hpsi : Psi2 (E.baseChange E.FunctionField) x = 0 := by
        rw [psi2_eq_sq _ h.1, ← hy, sub_self, zero_pow two_ne_zero]
      obtain ⟨r, rfl⟩ := psi2_zero_mem_base E hpsi
      simp [ptHInt_zero, ptHInt, poleDeg_base]
    · rw [WeierstrassCurve.Affine.Point.add_self_of_Y_ne hy]
      change poleDeg E ((E.baseChange E.FunctionField).addX x x
          ((E.baseChange E.FunctionField).slope x x y y)) = 4 * poleDeg E x
      set d := Psi2 (E.baseChange E.FunctionField) x
      have hd : d ≠ 0 := by
        rw [show d = (y - (E.baseChange E.FunctionField).negY x y) ^ 2 from psi2_eq_sq _ h.1]
        exact pow_ne_zero 2 (sub_ne_zero.mpr hy)
      have hfin : (fun v : HeightOneSpectrum E.CoordinateRing ↦
          (valFin E v).pole ((E.baseChange E.FunctionField).addX x x
            ((E.baseChange E.FunctionField).slope x x y y))) =
          (fun v ↦ ordFin E v d + 4 * (valFin E v).pole x) :=
        funext fun v ↦ local_doubling_pole E (valFin E v) h.1 hy
      have hinf := local_doubling_pole E (valInf E) h.1 hy
      have hsupp4 : (Function.support fun v : HeightOneSpectrum E.CoordinateRing ↦
          4 * (valFin E v).pole x).Finite :=
        (pole_fin_support_finite E x).subset fun v hv ↦ by
          simp only [Function.mem_support, ne_eq] at hv ⊢
          intro h0; exact hv (by rw [h0, mul_zero])
      unfold poleDeg
      rw [hfin, finsum_add_distrib (ordFin_support_finite E hd) hsupp4,
        ← mul_finsum, hinf]
      have hpf := product_formula E hd
      change (∑ᶠ v : HeightOneSpectrum E.CoordinateRing, ordFin E v d) +
        4 * (∑ᶠ v : HeightOneSpectrum E.CoordinateRing, (valFin E v).pole x) +
        (ordInf E d + 4 * (valInf E).pole x) =
        4 * ((∑ᶠ v : HeightOneSpectrum E.CoordinateRing, (valFin E v).pole x) + (valInf E).pole x)
      linear_combination hpf

lemma ptHInt_parallelogram (P Q : (E.baseChange E.FunctionField).Point) :
    ptHInt E (P + Q) + ptHInt E (P - Q) = 2 * ptHInt E P + 2 * ptHInt E Q := by
  classical
  cases P with
  | zero =>
    change ptHInt E (0 + Q) + ptHInt E (0 - Q) = 2 * ptHInt E 0 + 2 * ptHInt E Q
    rw [zero_add, zero_sub, ptHInt_neg, ptHInt_zero]; ring
  | some x₁ y₁ h₁ =>
    cases Q with
    | zero =>
      change ptHInt E (WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ + 0) +
        ptHInt E (WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ - 0) =
        2 * ptHInt E (WeierstrassCurve.Affine.Point.some x₁ y₁ h₁) + 2 * ptHInt E 0
      rw [add_zero, sub_zero, ptHInt_zero]; ring
    | some x₂ y₂ h₂ =>
      by_cases hx : x₁ = x₂
      · subst hx
        have heq1 := (WeierstrassCurve.Affine.equation_iff x₁ y₁).mp h₁.1
        have heq2 := (WeierstrassCurve.Affine.equation_iff x₁ y₂).mp h₂.1
        have hfac : (y₁ - y₂) * (y₁ - (E.baseChange E.FunctionField).negY x₁ y₂) = 0 := by
          unfold WeierstrassCurve.Affine.negY
          linear_combination heq1 - heq2
        rcases mul_eq_zero.mp hfac with hy1 | hy2
        · have hy : y₁ = y₂ := sub_eq_zero.mp hy1
          subst hy
          have hPQ : WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ =
              WeierstrassCurve.Affine.Point.some x₁ y₁ h₂ := rfl
          rw [← hPQ, sub_self, ptHInt_add_self, ptHInt_zero]; ring
        · have hy : y₁ = (E.baseChange E.FunctionField).negY x₁ y₂ := sub_eq_zero.mp hy2
          have hQneg : WeierstrassCurve.Affine.Point.some x₁ y₂ h₂ =
              -WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ := by
            rw [WeierstrassCurve.Affine.Point.neg_some]
            congr 1
            unfold WeierstrassCurve.Affine.negY at hy ⊢
            linear_combination hy
          rw [hQneg, add_neg_cancel, sub_neg_eq_add, ptHInt_add_self, ptHInt_neg, ptHInt_zero]
          ring
      · rw [WeierstrassCurve.Affine.Point.add_of_X_ne hx, sub_eq_add_neg,
          WeierstrassCurve.Affine.Point.neg_some, WeierstrassCurve.Affine.Point.add_of_X_ne hx]
        set x₃ := (E.baseChange E.FunctionField).addX x₁ x₂
            ((E.baseChange E.FunctionField).slope x₁ x₂ y₁ y₂)
        set x₄ := (E.baseChange E.FunctionField).addX x₁ x₂
            ((E.baseChange E.FunctionField).slope x₁ x₂ y₁ ((E.baseChange E.FunctionField).negY x₂ y₂))
        change poleDeg E x₃ + poleDeg E x₄ = 2 * poleDeg E x₁ + 2 * poleDeg E x₂
        have hne : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
        have hfin : (fun v : HeightOneSpectrum E.CoordinateRing ↦
            (valFin E v).pole x₃ + (valFin E v).pole x₄) =
            (fun v ↦ 2 * ordFin E v (x₁ - x₂) + (2 * (valFin E v).pole x₁ + 2 * (valFin E v).pole x₂)) :=
          funext fun v ↦ by
            have := local_add_sub_pole E (valFin E v) h₁.1 h₂.1 hx
            change (valFin E v).pole x₃ + (valFin E v).pole x₄ =
              2 * ordFin E v (x₁ - x₂) + 2 * (valFin E v).pole x₁ + 2 * (valFin E v).pole x₂ at this
            omega
        have hinf := local_add_sub_pole E (valInf E) h₁.1 h₂.1 hx
        have hsupp_d : (Function.support fun v : HeightOneSpectrum E.CoordinateRing ↦
            2 * ordFin E v (x₁ - x₂)).Finite :=
          (ordFin_support_finite E hne).subset fun v hv ↦ by
            simp only [Function.mem_support, ne_eq] at hv ⊢
            intro h0; exact hv (by rw [h0, mul_zero])
        have hsupp1 : (Function.support fun v : HeightOneSpectrum E.CoordinateRing ↦
            2 * (valFin E v).pole x₁).Finite :=
          (pole_fin_support_finite E x₁).subset fun v hv ↦ by
            simp only [Function.mem_support, ne_eq] at hv ⊢
            intro h0; exact hv (by rw [h0, mul_zero])
        have hsupp2 : (Function.support fun v : HeightOneSpectrum E.CoordinateRing ↦
            2 * (valFin E v).pole x₂).Finite :=
          (pole_fin_support_finite E x₂).subset fun v hv ↦ by
            simp only [Function.mem_support, ne_eq] at hv ⊢
            intro h0; exact hv (by rw [h0, mul_zero])
        have hsupp12 : (Function.support fun v : HeightOneSpectrum E.CoordinateRing ↦
            2 * (valFin E v).pole x₁ + 2 * (valFin E v).pole x₂).Finite :=
          (hsupp1.union hsupp2).subset fun v hv ↦ by
            simp only [Set.mem_union, Function.mem_support, ne_eq] at hv ⊢
            by_contra hnot
            simp only [not_or, not_not] at hnot
            exact hv (by rw [hnot.1, hnot.2, add_zero])
        have hsum_fin : (∑ᶠ v : HeightOneSpectrum E.CoordinateRing, (valFin E v).pole x₃) +
            (∑ᶠ v : HeightOneSpectrum E.CoordinateRing, (valFin E v).pole x₄) =
            2 * (∑ᶠ v : HeightOneSpectrum E.CoordinateRing, ordFin E v (x₁ - x₂)) +
            2 * (∑ᶠ v : HeightOneSpectrum E.CoordinateRing, (valFin E v).pole x₁) +
            2 * (∑ᶠ v : HeightOneSpectrum E.CoordinateRing, (valFin E v).pole x₂) := by
          rw [← finsum_add_distrib (pole_fin_support_finite E x₃) (pole_fin_support_finite E x₄),
            hfin, finsum_add_distrib hsupp_d hsupp12, finsum_add_distrib hsupp1 hsupp2,
            ← mul_finsum, ← mul_finsum, ← mul_finsum]
          ring
        unfold poleDeg
        have hpf := product_formula E hne
        change (∑ᶠ v : HeightOneSpectrum E.CoordinateRing, (valFin E v).pole x₃) + (valInf E).pole x₃ +
          ((∑ᶠ v : HeightOneSpectrum E.CoordinateRing, (valFin E v).pole x₄) + (valInf E).pole x₄) =
          2 * ((∑ᶠ v : HeightOneSpectrum E.CoordinateRing, (valFin E v).pole x₁) + (valInf E).pole x₁) +
          2 * ((∑ᶠ v : HeightOneSpectrum E.CoordinateRing, (valFin E v).pole x₂) + (valInf E).pole x₂)
        change (valInf E).pole x₃ + (valInf E).pole x₄ =
          2 * ordInf E (x₁ - x₂) + 2 * (valInf E).pole x₁ + 2 * (valInf E).pole x₂ at hinf
        linear_combination hsum_fin + hinf + 2 * hpf

lemma ptH_parallelogram (P Q : (E.baseChange E.FunctionField).Point) :
    ptH E (P + Q) + ptH E (P - Q) = 2 * ptH E P + 2 * ptH E Q := by
  have h := ptHInt_parallelogram E P Q
  rw [← ptH_coe E (P + Q), ← ptH_coe E (P - Q), ← ptH_coe E P, ← ptH_coe E Q] at h
  exact_mod_cast h

end GlobalHeight

end ParallelogramLaw


section HasseProof

open Polynomial WeierstrassCurve

section GenericPoint

variable {Ω : Type*} [Field Ω] [IsAlgClosed Ω]
variable (E : WeierstrassCurve.Affine Ω) [E.IsElliptic]

noncomputable def xR : E.CoordinateRing :=
  CoordinateRing.mk E (C X)

noncomputable def yR : E.CoordinateRing :=
  CoordinateRing.mk E Y

noncomputable def xK : E.FunctionField :=
  algebraMap E.CoordinateRing E.FunctionField (xR E)

noncomputable def yK : E.FunctionField :=
  algebraMap E.CoordinateRing E.FunctionField (yR E)

lemma xR_eq_XClass_zero : xR E = CoordinateRing.XClass E 0 := by
  unfold xR CoordinateRing.XClass; simp

lemma yR_eq_YClass_zero : yR E = CoordinateRing.YClass E (C 0) := by
  unfold yR CoordinateRing.YClass; simp

lemma xR_sub_base (x₀ : Ω) :
    xR E - algebraMap Ω E.CoordinateRing x₀ = CoordinateRing.XClass E x₀ := by
  change CoordinateRing.mk E (C X) - CoordinateRing.mk E (C (C x₀)) =
    CoordinateRing.mk E (C (X - C x₀))
  rw [← map_sub, ← map_sub]

lemma yR_sub_base (y₀ : Ω) :
    yR E - algebraMap Ω E.CoordinateRing y₀ = CoordinateRing.YClass E (C y₀) := by
  change CoordinateRing.mk E Y - CoordinateRing.mk E (C (C y₀)) =
    CoordinateRing.mk E (Y - C (C y₀))
  rw [← map_sub]

lemma xR_ne_zero : xR E ≠ 0 := by
  rw [xR_eq_XClass_zero]; exact CoordinateRing.XClass_ne_zero 0

lemma yR_ne_zero : yR E ≠ 0 := by
  rw [yR_eq_YClass_zero]; exact CoordinateRing.YClass_ne_zero (C 0)

lemma xK_ne_zero : xK E ≠ 0 :=
  map_ne_zero_K E (xR_ne_zero E)

lemma yK_ne_zero : yK E ≠ 0 :=
  map_ne_zero_K E (yR_ne_zero E)

lemma generic_equation_R :
    yR E ^ 2 + algebraMap Ω E.CoordinateRing E.a₁ * xR E * yR E +
      algebraMap Ω E.CoordinateRing E.a₃ * yR E =
    xR E ^ 3 + algebraMap Ω E.CoordinateRing E.a₂ * xR E ^ 2 +
      algebraMap Ω E.CoordinateRing E.a₄ * xR E + algebraMap Ω E.CoordinateRing E.a₆ := by
  have hpoly : E.polynomial =
      X ^ 2 + (C (C E.a₁) * C X + C (C E.a₃)) * X -
      (C X ^ 3 + C (C E.a₂) * C X ^ 2 + C (C E.a₄) * C X + C (C E.a₆)) := by
    unfold Affine.polynomial; simp [map_add, map_mul, map_pow]
  have h0 : AdjoinRoot.mk E.polynomial
      (X ^ 2 + (C (C E.a₁) * C X + C (C E.a₃)) * X -
      (C X ^ 3 + C (C E.a₂) * C X ^ 2 + C (C E.a₄) * C X + C (C E.a₆))) = 0 := by
    rw [← hpoly]; exact AdjoinRoot.mk_self
  rw [map_sub, map_add, map_add, map_add, map_add, map_mul, map_add, map_mul,
    map_mul, map_mul, map_pow, map_pow, map_pow] at h0
  change yR E ^ 2 + (algebraMap Ω E.CoordinateRing E.a₁ * xR E + algebraMap Ω E.CoordinateRing E.a₃) * yR E -
    (xR E ^ 3 + algebraMap Ω E.CoordinateRing E.a₂ * xR E ^ 2 +
      algebraMap Ω E.CoordinateRing E.a₄ * xR E + algebraMap Ω E.CoordinateRing E.a₆) = 0 at h0
  linear_combination h0

lemma generic_equation_K :
    (E.baseChange E.FunctionField).Equation (xK E) (yK E) := by
  rw [Affine.equation_iff]
  have h := congrArg (algebraMap E.CoordinateRing E.FunctionField) (generic_equation_R E)
  simp only [map_add, map_mul, map_pow, ← IsScalarTower.algebraMap_apply] at h
  exact h

lemma generic_nonsingular_K :
    (E.baseChange E.FunctionField).Nonsingular (xK E) (yK E) := by
  have hΔ : (E.baseChange E.FunctionField).Δ ≠ 0 := (ord_baseChange_Δ E (valInf E)).1
  exact (Affine.equation_iff_nonsingular_of_Δ_ne_zero hΔ).mp (generic_equation_K E)

lemma degR_xR : degR E (xR E) = 2 := by
  unfold degR
  have hx_alg : xR E = algebraMap (Polynomial Ω) E.CoordinateRing X := rfl
  rw [hx_alg, Algebra.norm_algebraMap_of_basis (CoordinateRing.basis E)]
  simp only [Fintype.card_fin, natDegree_pow, natDegree_X, mul_one]

lemma ordInf_xK : ordInf E (xK E) = -2 := by
  unfold xK
  rw [ordInf_algebraMap E (xR_ne_zero E), degR_xR]
  norm_num

lemma ordInf_yK : ordInf E (yK E) = -3 := by
  set v := valInf E
  have hx : xK E ≠ 0 := xK_ne_zero E
  have hy : yK E ≠ 0 := yK_ne_zero E
  have hox : v.ord (xK E) = -2 := ordInf_xK E
  have hle_x : v.leOrd (-2) (xK E) := Or.inr (by omega)
  have heq := (Affine.equation_iff (xK E) (yK E)).mp (generic_equation_K E)
  have hbase : ∀ c : Ω, v.leOrd 0 (algebraMap Ω E.FunctionField c) := fun c ↦ v.leOrd_base c
  have hrhs_ord : v.ord (xK E ^ 3 + (E.baseChange E.FunctionField).a₂ * xK E ^ 2 +
      (E.baseChange E.FunctionField).a₄ * xK E + (E.baseChange E.FunctionField).a₆) = -6 := by
    have hx3_ne : xK E ^ 3 ≠ 0 := pow_ne_zero 3 hx
    have hx3_ord : v.ord (xK E ^ 3) = -6 := by rw [v.ord_pow hx 3, hox]; ring
    have hrest : v.leOrd (-5) ((E.baseChange E.FunctionField).a₂ * xK E ^ 2 +
        (E.baseChange E.FunctionField).a₄ * xK E + (E.baseChange E.FunctionField).a₆) := by
      have t2 : v.leOrd (-5) ((E.baseChange E.FunctionField).a₂ * xK E ^ 2) :=
        v.leOrd_of_le (by simp only [Nat.cast_ofNat]; omega)
          (v.leOrd_mul (hbase E.a₂) (v.leOrd_pow hle_x 2))
      have t1 : v.leOrd (-5) ((E.baseChange E.FunctionField).a₄ * xK E) :=
        v.leOrd_of_le (by omega) (v.leOrd_mul (hbase E.a₄) hle_x)
      have t0 : v.leOrd (-5) (E.baseChange E.FunctionField).a₆ :=
        v.leOrd_of_le (by omega) (hbase E.a₆)
      exact v.leOrd_add (v.leOrd_add t2 t1) t0
    have hsum : xK E ^ 3 + (E.baseChange E.FunctionField).a₂ * xK E ^ 2 +
        (E.baseChange E.FunctionField).a₄ * xK E + (E.baseChange E.FunctionField).a₆ =
        xK E ^ 3 + ((E.baseChange E.FunctionField).a₂ * xK E ^ 2 +
        (E.baseChange E.FunctionField).a₄ * xK E + (E.baseChange E.FunctionField).a₆) := by ring
    rw [hsum]
    have h := v.ord_add_eq_of_leOrd hx3_ne (v.leOrd_of_le (by omega) hrest)
    rw [h.2, hx3_ord]
  have hy_lt : v.ord (yK E) ≤ -3 := by
    by_contra hgt
    have hge : -2 ≤ v.ord (yK E) := by omega
    have hle_y : v.leOrd (-2) (yK E) := Or.inr hge
    have hlhs : v.leOrd (-4) (yK E ^ 2 + (E.baseChange E.FunctionField).a₁ * xK E * yK E +
        (E.baseChange E.FunctionField).a₃ * yK E) := by
      have s2 : v.leOrd (-4) (yK E ^ 2) :=
        v.leOrd_of_le (by simp only [Nat.cast_ofNat]; omega) (v.leOrd_pow hle_y 2)
      have s1 : v.leOrd (-4) ((E.baseChange E.FunctionField).a₁ * xK E * yK E) :=
        v.leOrd_of_le (by omega)
          (v.leOrd_mul (v.leOrd_mul (hbase E.a₁) hle_x) hle_y)
      have s0 : v.leOrd (-4) ((E.baseChange E.FunctionField).a₃ * yK E) :=
        v.leOrd_of_le (by omega) (v.leOrd_mul (hbase E.a₃) hle_y)
      exact v.leOrd_add (v.leOrd_add s2 s1) s0
    rw [heq] at hlhs
    have hrhs_ne : xK E ^ 3 + (E.baseChange E.FunctionField).a₂ * xK E ^ 2 +
        (E.baseChange E.FunctionField).a₄ * xK E + (E.baseChange E.FunctionField).a₆ ≠ 0 := by
      intro h0; rw [h0, v.ord_zero] at hrhs_ord; omega
    exact v.not_leOrd_of_lt hrhs_ne (by omega) hlhs
  have hy2_ne : yK E ^ 2 ≠ 0 := pow_ne_zero 2 hy
  have hy2_ord : v.ord (yK E ^ 2) = 2 * v.ord (yK E) := by
    simpa only [Nat.cast_ofNat] using v.ord_pow hy 2
  have hle_y : v.leOrd (v.ord (yK E)) (yK E) := Or.inr le_rfl
  have hlhs_rest : v.leOrd (2 * v.ord (yK E) + 1)
      ((E.baseChange E.FunctionField).a₁ * xK E * yK E +
        (E.baseChange E.FunctionField).a₃ * yK E) := by
    have s1 : v.leOrd (2 * v.ord (yK E) + 1)
        ((E.baseChange E.FunctionField).a₁ * xK E * yK E) :=
      v.leOrd_of_le (by omega) (v.leOrd_mul (v.leOrd_mul (hbase E.a₁) hle_x) hle_y)
    have s0 : v.leOrd (2 * v.ord (yK E) + 1) ((E.baseChange E.FunctionField).a₃ * yK E) :=
      v.leOrd_of_le (by omega) (v.leOrd_mul (hbase E.a₃) hle_y)
    exact v.leOrd_add s1 s0
  have hlhs_eq : yK E ^ 2 + (E.baseChange E.FunctionField).a₁ * xK E * yK E +
      (E.baseChange E.FunctionField).a₃ * yK E =
      yK E ^ 2 + ((E.baseChange E.FunctionField).a₁ * xK E * yK E +
      (E.baseChange E.FunctionField).a₃ * yK E) := by ring
  have hlhs_ord := v.ord_add_eq_of_leOrd hy2_ne (v.leOrd_of_le (by omega) hlhs_rest)
  rw [← hlhs_eq, heq, hrhs_ord, hy2_ord] at hlhs_ord
  change v.ord (yK E) = -3
  omega

lemma pole_fin_algebraMap (v : HeightOneSpectrum E.CoordinateRing) (f : E.CoordinateRing) :
    (valFin E v).pole (algebraMap E.CoordinateRing E.FunctionField f) = 0 := by
  by_cases hf : f = 0
  · simp [hf, ValOrd.pole_zero]
  · unfold ValOrd.pole
    rw [if_neg (map_ne_zero_K E hf)]
    change max 0 (-ordFin E v (algebraMap E.CoordinateRing E.FunctionField f)) = 0
    rw [ordFin_algebraMap E v hf]
    omega

lemma leOrd_fin_algebraMap (v : HeightOneSpectrum E.CoordinateRing) (f : E.CoordinateRing) :
    (valFin E v).leOrd 0 (algebraMap E.CoordinateRing E.FunctionField f) := by
  have := (valFin E v).leOrd_neg_pole (algebraMap E.CoordinateRing E.FunctionField f)
  rwa [pole_fin_algebraMap E v f, neg_zero] at this

lemma ptH_generic_pow (m : ℕ) (hm : 1 ≤ m)
    (hns : (E.baseChange E.FunctionField).Nonsingular (xK E ^ m) (yK E ^ m)) :
    ptH E (Affine.Point.some (xK E ^ m) (yK E ^ m) hns) = 2 * m := by
  have hfin : ∀ v : HeightOneSpectrum E.CoordinateRing, (valFin E v).pole (xK E ^ m) = 0 := fun v ↦ by
    have : xK E ^ m = algebraMap E.CoordinateRing E.FunctionField (xR E ^ m) := by
      unfold xK; rw [map_pow]
    rw [this]; exact pole_fin_algebraMap E v (xR E ^ m)
  have hinf : (valInf E).pole (xK E ^ m) = 2 * (m : ℤ) := by
    unfold ValOrd.pole
    rw [if_neg (pow_ne_zero m (xK_ne_zero E))]
    change max 0 (-ordInf E (xK E ^ m)) = 2 * (m : ℤ)
    rw [ordInf_pow E (xK_ne_zero E) m, ordInf_xK E]
    omega
  have hint : ptHInt E (Affine.Point.some (xK E ^ m) (yK E ^ m) hns) = 2 * (m : ℤ) := by
    change poleDeg E (xK E ^ m) = 2 * (m : ℤ)
    unfold poleDeg
    simp only [hfin, finsum_zero, zero_add, hinf]
  have hcoe := ptH_coe E (Affine.Point.some (xK E ^ m) (yK E ^ m) hns)
  rw [hint] at hcoe
  exact_mod_cast hcoe

end GenericPoint

section FiniteFieldFrobenius

lemma sub_pow_prime_pow {R : Type*} [CommRing R] {p : ℕ} [Fact (Nat.Prime p)] [CharP R p]
    (n : ℕ) (x y : R) : (x - y) ^ p ^ n = x ^ p ^ n - y ^ p ^ n := by
  have h := add_pow_char_pow (x - y) y p n
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

lemma mem_range_iff_pow_card_eq (F : Type) [Field F] [Fintype F]
    (z : AlgebraicClosure F) :
    z ^ Fintype.card F = z ↔ z ∈ Set.range (algebraMap F (AlgebraicClosure F)) := by
  let q := Fintype.card F
  have hq : 2 ≤ q := Fintype.one_lt_card
  constructor
  · intro hz
    let P : Polynomial (AlgebraicClosure F) := X ^ q - X
    have hP_ne : P ≠ 0 := by
      intro h0
      have hc := congrArg (fun f ↦ f.coeff q) h0
      simp only [P, coeff_sub, coeff_X_pow, coeff_X, coeff_zero, ↓reduceIte] at hc
      have hq1 : 1 ≠ q := by omega
      rw [if_neg hq1, sub_zero] at hc
      exact one_ne_zero hc
    have hdeg : P.natDegree = q := by
      have hlt : (X : Polynomial (AlgebraicClosure F)).natDegree <
          (X ^ q : Polynomial (AlgebraicClosure F)).natDegree := by
        rw [natDegree_X, natDegree_X_pow]; omega
      rw [show P = X ^ q - X from rfl, natDegree_sub_eq_left_of_natDegree_lt hlt, natDegree_X_pow]
    let S : Finset (AlgebraicClosure F) := Finset.univ.image (algebraMap F (AlgebraicClosure F))
    have hS_sub : S ⊆ P.roots.toFinset := by
      intro w hw
      simp only [S, Finset.mem_image, Finset.mem_univ, true_and] at hw
      obtain ⟨a, rfl⟩ := hw
      rw [Multiset.mem_toFinset, mem_roots hP_ne, IsRoot.def]
      simp only [P, eval_sub, eval_pow, eval_X, ← map_pow]
      change algebraMap F (AlgebraicClosure F) (a ^ Fintype.card F) -
        algebraMap F (AlgebraicClosure F) a = 0
      rw [FiniteField.pow_card, sub_self]
    have hS_card : S.card = q := by
      rw [Finset.card_image_of_injective _ (RingHom.injective _), Finset.card_univ]
    have hR_card : P.roots.toFinset.card ≤ q := by
      calc P.roots.toFinset.card ≤ P.roots.card := Multiset.toFinset_card_le _
        _ ≤ P.natDegree := Polynomial.card_roots' P
        _ = q := hdeg
    have hS_eq : S = P.roots.toFinset :=
      Finset.eq_of_subset_of_card_le hS_sub (by omega)
    have hz_mem : z ∈ S := by
      rw [hS_eq, Multiset.mem_toFinset, mem_roots hP_ne, IsRoot.def]
      simp only [P, eval_sub, eval_pow, eval_X]
      change z ^ Fintype.card F - z = 0
      rw [hz, sub_self]
    have hmem' : ∃ a : F, algebraMap F (AlgebraicClosure F) a = z := by
      simpa only [S, Finset.mem_image, Finset.mem_univ, true_and] using hz_mem
    exact Set.mem_range.mpr hmem'
  · rintro ⟨a, rfl⟩
    rw [← map_pow, FiniteField.pow_card]

lemma valInf_pole_xMinus {Ω : Type*} [Field Ω] [IsAlgClosed Ω]
    (E : WeierstrassCurve.Affine Ω) [E.IsElliptic] [DecidableEq E.FunctionField]
    {q : ℕ} (hq : 2 ≤ q)
    (hQ_eq : (E.baseChange E.FunctionField).Equation (xK E ^ q) (yK E ^ q)) :
    (valInf E).pole ((E.baseChange E.FunctionField).addX (xK E ^ q) (xK E)
      ((E.baseChange E.FunctionField).slope (xK E ^ q) (xK E) (yK E ^ q)
        ((E.baseChange E.FunctionField).negY (xK E) (yK E)))) = 2 := by
  set v := valInf E
  have hxq_ne : xK E ^ q ≠ xK E := by
    intro heq
    have h1 := congrArg (ordInf E) heq
    rw [ordInf_pow E (xK_ne_zero E) q, ordInf_xK E] at h1
    omega
  set xMinus := (E.baseChange E.FunctionField).addX (xK E ^ q) (xK E)
      ((E.baseChange E.FunctionField).slope (xK E ^ q) (xK E) (yK E ^ q)
        ((E.baseChange E.FunctionField).negY (xK E) (yK E)))
  have hne : xK E ^ q - xK E ≠ 0 := sub_ne_zero.mpr hxq_ne
  have hox : v.ord (xK E) = -2 := ordInf_xK E
  have hoy : v.ord (yK E) = -3 := ordInf_yK E
  have hoxq : v.ord (xK E ^ q) = -2 * (q : ℤ) := by rw [v.ord_pow (xK_ne_zero E) q, hox]; ring
  have hoyq : v.ord (yK E ^ q) = -3 * (q : ℤ) := by rw [v.ord_pow (yK_ne_zero E) q, hoy]; ring
  have hden_ord : v.ord ((xK E ^ q - xK E) ^ 2) = -4 * (q : ℤ) := by
    have hsub := v.ord_sub_eq_left (pow_ne_zero q (xK_ne_zero E)) (xK_ne_zero E) (by omega)
    rw [v.ord_pow hne 2, hsub.2, hoxq]; norm_num; ring
  have hnum_eq : (xK E ^ q - xK E) ^ 2 * xMinus =
      (xK E ^ q) ^ 2 * xK E +
      (2 * yK E ^ q * yK E + (E.baseChange E.FunctionField).a₁ * xK E * yK E ^ q +
        (E.baseChange E.FunctionField).a₃ * yK E ^ q +
        (E.baseChange E.FunctionField).a₁ * xK E ^ q * yK E +
        (E.baseChange E.FunctionField).a₃ * yK E +
        ((E.baseChange E.FunctionField).a₁ ^ 2 + 2 * (E.baseChange E.FunctionField).a₂) *
          xK E ^ q * xK E +
        (E.baseChange E.FunctionField).a₁ * (E.baseChange E.FunctionField).a₃ * (xK E ^ q + xK E) +
        (E.baseChange E.FunctionField).a₄ * (xK E ^ q + xK E) +
        (E.baseChange E.FunctionField).a₃ ^ 2 + 2 * (E.baseChange E.FunctionField).a₆ +
        xK E ^ q * xK E ^ 2) :=
    addX_sub_numerator (E.baseChange E.FunctionField) hQ_eq (generic_equation_K E) hxq_ne
  have hlead_ne : (xK E ^ q) ^ 2 * xK E ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 (pow_ne_zero q (xK_ne_zero E))) (xK_ne_zero E)
  have hlead_ord : v.ord ((xK E ^ q) ^ 2 * xK E) = -4 * (q : ℤ) - 2 := by
    rw [v.ord_mul (pow_ne_zero 2 (pow_ne_zero q (xK_ne_zero E))) (xK_ne_zero E),
      v.ord_pow (pow_ne_zero q (xK_ne_zero E)) 2, hoxq, hox]
    norm_num; ring
  have hbase : ∀ c : Ω, v.leOrd 0 (algebraMap Ω E.FunctionField c) := fun c ↦ v.leOrd_base c
  have hlx : v.leOrd (-2) (xK E) := Or.inr (by omega)
  have hly : v.leOrd (-3) (yK E) := Or.inr (by omega)
  have hlxq : v.leOrd (-2 * (q : ℤ)) (xK E ^ q) := Or.inr (by omega)
  have hlyq : v.leOrd (-3 * (q : ℤ)) (yK E ^ q) := Or.inr (by omega)
  have hsumx : v.leOrd (-2 * (q : ℤ)) (xK E ^ q + xK E) :=
    v.leOrd_add hlxq (v.leOrd_of_le (by omega) hlx)
  set M : ℤ := -4 * (q : ℤ) - 1
  have ht1 : v.leOrd M (2 * yK E ^ q * yK E) :=
    v.leOrd_of_le (by omega) (v.leOrd_mul (v.leOrd_mul (v.leOrd_natCast 2) hlyq) hly)
  have ht2 : v.leOrd M ((E.baseChange E.FunctionField).a₁ * xK E * yK E ^ q) :=
    v.leOrd_of_le (by omega) (v.leOrd_mul (v.leOrd_mul (hbase E.a₁) hlx) hlyq)
  have ht3 : v.leOrd M ((E.baseChange E.FunctionField).a₃ * yK E ^ q) :=
    v.leOrd_of_le (by omega) (v.leOrd_mul (hbase E.a₃) hlyq)
  have ht4 : v.leOrd M ((E.baseChange E.FunctionField).a₁ * xK E ^ q * yK E) :=
    v.leOrd_of_le (by omega) (v.leOrd_mul (v.leOrd_mul (hbase E.a₁) hlxq) hly)
  have ht5 : v.leOrd M ((E.baseChange E.FunctionField).a₃ * yK E) :=
    v.leOrd_of_le (by omega) (v.leOrd_mul (hbase E.a₃) hly)
  have ht6 : v.leOrd M (((E.baseChange E.FunctionField).a₁ ^ 2 +
      2 * (E.baseChange E.FunctionField).a₂) * xK E ^ q * xK E) := by
    have hc : v.leOrd 0 ((E.baseChange E.FunctionField).a₁ ^ 2 +
        2 * (E.baseChange E.FunctionField).a₂) :=
      v.leOrd_add (by simpa using v.leOrd_pow (hbase E.a₁) 2)
        (by simpa using v.leOrd_mul (v.leOrd_natCast 2) (hbase E.a₂))
    exact v.leOrd_of_le (by omega) (v.leOrd_mul (v.leOrd_mul hc hlxq) hlx)
  have ht7 : v.leOrd M ((E.baseChange E.FunctionField).a₁ * (E.baseChange E.FunctionField).a₃ *
      (xK E ^ q + xK E)) :=
    v.leOrd_of_le (by omega) (v.leOrd_mul (v.leOrd_mul (hbase E.a₁) (hbase E.a₃)) hsumx)
  have ht8 : v.leOrd M ((E.baseChange E.FunctionField).a₄ * (xK E ^ q + xK E)) :=
    v.leOrd_of_le (by omega) (v.leOrd_mul (hbase E.a₄) hsumx)
  have ht9 : v.leOrd M ((E.baseChange E.FunctionField).a₃ ^ 2) :=
    v.leOrd_of_le (by simp only [Nat.cast_ofNat]; omega) (v.leOrd_pow (hbase E.a₃) 2)
  have ht10 : v.leOrd M (2 * (E.baseChange E.FunctionField).a₆) :=
    v.leOrd_of_le (by omega) (v.leOrd_mul (v.leOrd_natCast 2) (hbase E.a₆))
  have ht11 : v.leOrd M (xK E ^ q * xK E ^ 2) :=
    v.leOrd_of_le (by simp only [Nat.cast_ofNat]; omega) (v.leOrd_mul hlxq (v.leOrd_pow hlx 2))
  have htail := v.leOrd_add (v.leOrd_add (v.leOrd_add (v.leOrd_add (v.leOrd_add
    (v.leOrd_add (v.leOrd_add (v.leOrd_add (v.leOrd_add (v.leOrd_add ht1 ht2) ht3) ht4) ht5)
    ht6) ht7) ht8) ht9) ht10) ht11
  have hnum_ord := v.ord_add_eq_of_leOrd hlead_ne (v.leOrd_of_le (by omega) htail)
  rw [← hnum_eq] at hnum_ord
  have hxM_ne : xMinus ≠ 0 := right_ne_zero_of_mul hnum_ord.1
  have hmul_ord := v.ord_mul (pow_ne_zero 2 hne) hxM_ne
  rw [hnum_ord.2, hden_ord, hlead_ord] at hmul_ord
  unfold ValOrd.pole
  rw [if_neg hxM_ne]
  omega

lemma valFin_pole_xMinus {Ω : Type*} [Field Ω] [IsAlgClosed Ω]
    (E : WeierstrassCurve.Affine Ω) [E.IsElliptic] [DecidableEq E.FunctionField]
    {q : ℕ} (hq : 2 ≤ q)
    (hsub_q : ∀ x y : E.CoordinateRing, (x - y) ^ q = x ^ q - y ^ q)
    (hEq_frob : ∀ {x₀ y₀ : Ω}, E.Equation x₀ y₀ → E.Equation (x₀ ^ q) (y₀ ^ q))
    (v : HeightOneSpectrum E.CoordinateRing) {x₀ y₀ : Ω}
    (hns : E.Nonsingular x₀ y₀) (hv : v.asIdeal = CoordinateRing.XYIdeal E x₀ (C y₀)) :
    (valFin E v).pole ((E.baseChange E.FunctionField).addX (xK E ^ q) (xK E)
      ((E.baseChange E.FunctionField).slope (xK E ^ q) (xK E) (yK E ^ q)
        ((E.baseChange E.FunctionField).negY (xK E) (yK E)))) =
      if (x₀ ^ q = x₀ ∧ y₀ ^ q = y₀) then 2 else 0 := by
  have _ : IsDedekindDomain E.CoordinateRing := isDedekindDomain_coordinateRing E
  have hxq_ne : xK E ^ q ≠ xK E := by
    intro heq
    have h1 := congrArg (ordInf E) heq
    rw [ordInf_pow E (xK_ne_zero E) q, ordInf_xK E] at h1
    omega
  set xMinus := (E.baseChange E.FunctionField).addX (xK E ^ q) (xK E)
      ((E.baseChange E.FunctionField).slope (xK E ^ q) (xK E) (yK E ^ q)
        ((E.baseChange E.FunctionField).negY (xK E) (yK E)))
  set D_R : E.CoordinateRing := xR E ^ q - xR E
  set N_R : E.CoordinateRing := yR E ^ q + yR E + algebraMap Ω E.CoordinateRing E.a₁ * xR E +
      algebraMap Ω E.CoordinateRing E.a₃
  set D_K : E.FunctionField := algebraMap E.CoordinateRing E.FunctionField D_R
  set N_K : E.FunctionField := algebraMap E.CoordinateRing E.FunctionField N_R
  have hDK_eq : D_K = xK E ^ q - xK E := by
    simp only [D_K, D_R, xK, map_sub, map_pow]
  have hNK_eq : N_K = yK E ^ q - (E.baseChange E.FunctionField).negY (xK E) (yK E) := by
    unfold Affine.negY
    simp only [N_K, N_R, xK, yK, map_add, map_mul, map_pow, ← IsScalarTower.algebraMap_apply]
    change yK E ^ q + yK E + (E.baseChange E.FunctionField).a₁ * xK E +
        (E.baseChange E.FunctionField).a₃ =
      yK E ^ q - (-yK E - (E.baseChange E.FunctionField).a₁ * xK E -
        (E.baseChange E.FunctionField).a₃)
    ring
  have hDK_ne : D_K ≠ 0 := by rw [hDK_eq]; exact sub_ne_zero.mpr hxq_ne
  set L : E.FunctionField := N_K / D_K
  have hxMinus_eq : xMinus = L ^ 2 + (E.baseChange E.FunctionField).a₁ * L -
      (E.baseChange E.FunctionField).a₂ - xK E ^ q - xK E := by
    unfold xMinus Affine.addX
    rw [Affine.slope_of_X_ne hxq_ne, ← hDK_eq, ← hNK_eq]
  have hpole_of_le0 : (valFin E v).leOrd 0 L → (valFin E v).pole xMinus = 0 := by
    intro hL
    have hle : (valFin E v).leOrd 0 xMinus := by
      rw [hxMinus_eq]
      have h1 : (valFin E v).leOrd 0 (L ^ 2) := by simpa using (valFin E v).leOrd_pow hL 2
      have h2 : (valFin E v).leOrd 0 ((E.baseChange E.FunctionField).a₁ * L) := by
        simpa using (valFin E v).leOrd_mul ((valFin E v).leOrd_base E.a₁) hL
      have h3 : (valFin E v).leOrd 0 (E.baseChange E.FunctionField).a₂ :=
        (valFin E v).leOrd_base E.a₂
      have h4 : (valFin E v).leOrd 0 (xK E ^ q) := by
        have : xK E ^ q = algebraMap E.CoordinateRing E.FunctionField (xR E ^ q) := by
          unfold xK; rw [map_pow]
        rw [this]; exact leOrd_fin_algebraMap E v _
      have h5 : (valFin E v).leOrd 0 (xK E) := leOrd_fin_algebraMap E v (xR E)
      exact (valFin E v).leOrd_sub ((valFin E v).leOrd_sub
        ((valFin E v).leOrd_sub ((valFin E v).leOrd_add h1 h2) h3) h4) h5
    exact le_antisymm ((valFin E v).pole_le_of_leOrd le_rfl (by simpa using hle))
      ((valFin E v).pole_nonneg xMinus)
  have hpole_of_neg1 : L ≠ 0 → (valFin E v).ord L = -1 → (valFin E v).pole xMinus = 2 := by
    intro hL0 hL_ord
    have hL2_ne : L ^ 2 ≠ 0 := pow_ne_zero 2 hL0
    have hL2_ord : (valFin E v).ord (L ^ 2) = -2 := by
      rw [(valFin E v).ord_pow hL0 2, hL_ord]; norm_num
    have hrest : (valFin E v).leOrd (-1) ((E.baseChange E.FunctionField).a₁ * L -
        (E.baseChange E.FunctionField).a₂ - xK E ^ q - xK E) := by
      have hL : (valFin E v).leOrd (-1) L := Or.inr (by omega)
      have h2 : (valFin E v).leOrd (-1) ((E.baseChange E.FunctionField).a₁ * L) := by
        simpa using (valFin E v).leOrd_mul ((valFin E v).leOrd_base E.a₁) hL
      have h3 : (valFin E v).leOrd (-1) (E.baseChange E.FunctionField).a₂ :=
        (valFin E v).leOrd_of_le (by omega) ((valFin E v).leOrd_base E.a₂)
      have h4 : (valFin E v).leOrd (-1) (xK E ^ q) := by
        have : xK E ^ q = algebraMap E.CoordinateRing E.FunctionField (xR E ^ q) := by
          unfold xK; rw [map_pow]
        rw [this]; exact (valFin E v).leOrd_of_le (by omega) (leOrd_fin_algebraMap E v _)
      have h5 : (valFin E v).leOrd (-1) (xK E) :=
        (valFin E v).leOrd_of_le (by omega) (leOrd_fin_algebraMap E v (xR E))
      exact (valFin E v).leOrd_sub ((valFin E v).leOrd_sub ((valFin E v).leOrd_sub h2 h3) h4) h5
    have hsum : xMinus = L ^ 2 + ((E.baseChange E.FunctionField).a₁ * L -
        (E.baseChange E.FunctionField).a₂ - xK E ^ q - xK E) := by
      rw [hxMinus_eq]; ring
    have hord := (valFin E v).ord_add_eq_of_leOrd hL2_ne ((valFin E v).leOrd_of_le (by omega) hrest)
    rw [← hsum] at hord
    unfold ValOrd.pole
    rw [if_neg hord.1, hord.2, hL2_ord]
    omega
  have hord_eq_zero_of_eval_ne : ∀ f : E.CoordinateRing, evalPoint E hns.1 f ≠ 0 →
      f ≠ 0 ∧ (valFin E v).ord (algebraMap E.CoordinateRing E.FunctionField f) = 0 := by
    intro f hne
    have hnot : f ∉ v.asIdeal := by
      rw [hv, ← ker_evalPoint E hns.1, RingHom.mem_ker]; exact hne
    have hf0 : f ≠ 0 := fun h0 ↦ hnot (h0 ▸ Ideal.zero_mem _)
    refine ⟨hf0, ?_⟩
    change ordFin E v (algebraMap E.CoordinateRing E.FunctionField f) = 0
    unfold ordFin
    rw [if_neg (map_ne_zero_K E hf0), HeightOneSpectrum.valuation_of_algebraMap,
      HeightOneSpectrum.intValuation_eq_one_iff.mpr hnot]
    simp
  have hleOrd1_of_eval_eq : ∀ f : E.CoordinateRing, evalPoint E hns.1 f = 0 →
      (valFin E v).leOrd 1 (algebraMap E.CoordinateRing E.FunctionField f) := by
    intro f heq
    by_cases hf0 : f = 0
    · left; simp [hf0]
    · right
      have hmem : f ∈ v.asIdeal := by
        rw [hv, ← ker_evalPoint E hns.1, RingHom.mem_ker]; exact heq
      change 1 ≤ ordFin E v (algebraMap E.CoordinateRing E.FunctionField f)
      rw [ordFin_algebraMap E v hf0]
      have hdvd : v.asIdeal ^ 1 ∣ Ideal.span {f} := by
        rw [pow_one, Ideal.dvd_iff_le]
        exact (Ideal.span_singleton_le_iff_mem v.asIdeal).mpr hmem
      have hge := (FiniteMultiplicity.of_prime_left v.prime
        (mt Ideal.span_singleton_eq_bot.mp hf0)).le_multiplicity_of_pow_dvd hdvd
      exact_mod_cast hge
  have hD_expand : D_R = CoordinateRing.XClass E x₀ ^ q - CoordinateRing.XClass E x₀ +
      algebraMap Ω E.CoordinateRing (x₀ ^ q - x₀) := by
    have hx := xR_sub_base E x₀
    have h1 : CoordinateRing.XClass E x₀ ^ q =
        xR E ^ q - algebraMap Ω E.CoordinateRing (x₀ ^ q) := by
      rw [← hx, hsub_q (xR E) (algebraMap Ω E.CoordinateRing x₀), map_pow]
    rw [h1, ← hx, map_sub]; ring
  by_cases hx0 : x₀ ^ q = x₀
  · have hD_simp : D_R = CoordinateRing.XClass E x₀ ^ q - CoordinateRing.XClass E x₀ := by
      rw [hD_expand, hx0, sub_self, map_zero, add_zero]
    have hDK_simp : D_K =
        algebraMap E.CoordinateRing E.FunctionField (CoordinateRing.XClass E x₀) ^ q -
        algebraMap E.CoordinateRing E.FunctionField (CoordinateRing.XClass E x₀) := by
      unfold D_K; rw [hD_simp, map_sub, map_pow]
    by_cases hy0 : y₀ ^ q = y₀
    · rw [if_pos ⟨hx0, hy0⟩]
      by_cases hneg : y₀ = E.negY x₀ y₀
      · obtain ⟨hY1, hX2⟩ := ordFin_YClass_and_XClass_of_eq_negY E v hns hv hneg
        have hXK_ne : algebraMap E.CoordinateRing E.FunctionField (CoordinateRing.XClass E x₀) ≠ 0 :=
          map_ne_zero_K E (CoordinateRing.XClass_ne_zero x₀)
        have hYK_ne : algebraMap E.CoordinateRing E.FunctionField (CoordinateRing.YClass E (C y₀)) ≠ 0 :=
          map_ne_zero_K E (CoordinateRing.YClass_ne_zero (C y₀))
        have hD_ord : (valFin E v).ord D_K = 2 := by
          have h1 : D_K = -algebraMap E.CoordinateRing E.FunctionField (CoordinateRing.XClass E x₀) +
              algebraMap E.CoordinateRing E.FunctionField (CoordinateRing.XClass E x₀) ^ q := by
            rw [hDK_simp]; ring
          rw [h1]
          have hlt : (valFin E v).ord (-algebraMap E.CoordinateRing E.FunctionField
              (CoordinateRing.XClass E x₀)) <
              (valFin E v).ord (algebraMap E.CoordinateRing E.FunctionField
                (CoordinateRing.XClass E x₀) ^ q) := by
            rw [(valFin E v).ord_neg, (valFin E v).ord_pow hXK_ne q]
            change ordFin E v _ < q * ordFin E v _
            rw [hX2]; omega
          have h := (valFin E v).ord_add_eq_left (neg_ne_zero.mpr hXK_ne) (pow_ne_zero q hXK_ne) hlt
          rw [h.2, (valFin E v).ord_neg]; exact hX2
        have hN_expand : N_R = CoordinateRing.YClass E (C y₀) +
            (CoordinateRing.YClass E (C y₀) ^ q +
              algebraMap Ω E.CoordinateRing E.a₁ * CoordinateRing.XClass E x₀) := by
          have hx := xR_sub_base E x₀
          have hy := yR_sub_base E y₀
          have hyq : CoordinateRing.YClass E (C y₀) ^ q =
              yR E ^ q - algebraMap Ω E.CoordinateRing (y₀ ^ q) := by
            rw [← hy, hsub_q (yR E) (algebraMap Ω E.CoordinateRing y₀), map_pow]
          have h2y : 2 * y₀ + E.a₁ * x₀ + E.a₃ = 0 := by
            unfold Affine.negY at hneg; linear_combination hneg
          have h2yR : algebraMap Ω E.CoordinateRing (2 * y₀ + E.a₁ * x₀ + E.a₃) = 0 := by
            rw [h2y, map_zero]
          simp only [map_add, map_mul, map_ofNat] at h2yR
          rw [hyq, hy0, ← hy, ← hx]
          unfold N_R
          linear_combination h2yR
        have hNK_expand : N_K =
            algebraMap E.CoordinateRing E.FunctionField (CoordinateRing.YClass E (C y₀)) +
            (algebraMap E.CoordinateRing E.FunctionField (CoordinateRing.YClass E (C y₀)) ^ q +
              (E.baseChange E.FunctionField).a₁ *
                algebraMap E.CoordinateRing E.FunctionField (CoordinateRing.XClass E x₀)) := by
          unfold N_K
          rw [hN_expand, map_add, map_add, map_pow, map_mul, ← IsScalarTower.algebraMap_apply]
          rfl
        have hN_tail : (valFin E v).leOrd 2
            (algebraMap E.CoordinateRing E.FunctionField (CoordinateRing.YClass E (C y₀)) ^ q +
              (E.baseChange E.FunctionField).a₁ *
                algebraMap E.CoordinateRing E.FunctionField (CoordinateRing.XClass E x₀)) := by
          have t1 : (valFin E v).leOrd 2
              (algebraMap E.CoordinateRing E.FunctionField (CoordinateRing.YClass E (C y₀)) ^ q) := by
            right; rw [(valFin E v).ord_pow hYK_ne q]; change 2 ≤ q * ordFin E v _
            rw [hY1]; omega
          have t2 : (valFin E v).leOrd 2 ((E.baseChange E.FunctionField).a₁ *
              algebraMap E.CoordinateRing E.FunctionField (CoordinateRing.XClass E x₀)) := by
            have hX_le : (valFin E v).leOrd 2
                (algebraMap E.CoordinateRing E.FunctionField (CoordinateRing.XClass E x₀)) :=
              Or.inr (by change 2 ≤ ordFin E v _; rw [hX2])
            simpa using (valFin E v).leOrd_mul ((valFin E v).leOrd_base E.a₁) hX_le
          exact (valFin E v).leOrd_add t1 t2
        have hN_ord := (valFin E v).ord_add_eq_of_leOrd hYK_ne
          (by change (valFin E v).leOrd (ordFin E v _ + 1) _; rw [hY1]; exact hN_tail)
        rw [← hNK_expand] at hN_ord
        have hL_ne : L ≠ 0 := div_ne_zero hN_ord.1 hDK_ne
        have hL_ord : (valFin E v).ord L = -1 := by
          rw [(valFin E v).ord_div hN_ord.1 hDK_ne, hN_ord.2, hD_ord]
          change ordFin E v _ - 2 = -1
          rw [hY1]; norm_num
        exact hpole_of_neg1 hL_ne hL_ord
      · have hX1 := ordFin_XClass_of_ne_negY E v hns hv hneg
        have hXK_ne : algebraMap E.CoordinateRing E.FunctionField (CoordinateRing.XClass E x₀) ≠ 0 :=
          map_ne_zero_K E (CoordinateRing.XClass_ne_zero x₀)
        have hD_ord : (valFin E v).ord D_K = 1 := by
          have h1 : D_K = -algebraMap E.CoordinateRing E.FunctionField (CoordinateRing.XClass E x₀) +
              algebraMap E.CoordinateRing E.FunctionField (CoordinateRing.XClass E x₀) ^ q := by
            rw [hDK_simp]; ring
          rw [h1]
          have hlt : (valFin E v).ord (-algebraMap E.CoordinateRing E.FunctionField
              (CoordinateRing.XClass E x₀)) <
              (valFin E v).ord (algebraMap E.CoordinateRing E.FunctionField
                (CoordinateRing.XClass E x₀) ^ q) := by
            rw [(valFin E v).ord_neg, (valFin E v).ord_pow hXK_ne q]
            change ordFin E v _ < q * ordFin E v _
            rw [hX1]; omega
          have h := (valFin E v).ord_add_eq_left (neg_ne_zero.mpr hXK_ne) (pow_ne_zero q hXK_ne) hlt
          rw [h.2, (valFin E v).ord_neg]; exact hX1
        have hev_N : evalPoint E hns.1 N_R ≠ 0 := by
          unfold N_R
          rw [map_add, map_add, map_add, map_pow, map_mul,
            AlgHom.commutes, AlgHom.commutes]
          change evalPoint E hns.1 (yR E) ^ q + evalPoint E hns.1 (yR E) +
            E.a₁ * evalPoint E hns.1 (xR E) + E.a₃ ≠ 0
          unfold xR yR
          rw [evalPoint_X, evalPoint_Y, hy0]
          intro h0
          apply hneg
          unfold Affine.negY; linear_combination h0
        obtain ⟨hNR0, hN_ord⟩ := hord_eq_zero_of_eval_ne N_R hev_N
        have hNK0 : N_K ≠ 0 := map_ne_zero_K E hNR0
        have hL_ne : L ≠ 0 := div_ne_zero hNK0 hDK_ne
        have hL_ord : (valFin E v).ord L = -1 := by
          rw [(valFin E v).ord_div hNK0 hDK_ne, hN_ord, hD_ord]; norm_num
        exact hpole_of_neg1 hL_ne hL_ord
    · rw [if_neg (fun h ↦ hy0 h.2)]
      have heq_frob : E.Equation x₀ (y₀ ^ q) := by
        have := hEq_frob hns.1; rwa [hx0] at this
      have hfac : (y₀ ^ q - y₀) * (y₀ ^ q - E.negY x₀ y₀) = 0 := by
        have h1 := (Affine.equation_iff x₀ (y₀ ^ q)).mp heq_frob
        have h2 := (Affine.equation_iff x₀ y₀).mp hns.1
        unfold Affine.negY; linear_combination h1 - h2
      have hyq_neg : y₀ ^ q = E.negY x₀ y₀ := by
        rcases mul_eq_zero.mp hfac with h1 | h2
        · exact absurd (sub_eq_zero.mp h1) hy0
        · exact sub_eq_zero.mp h2
      have hneg : y₀ ≠ E.negY x₀ y₀ := fun h ↦ hy0 (hyq_neg.trans h.symm)
      have hX1 := ordFin_XClass_of_ne_negY E v hns hv hneg
      have hXK_ne : algebraMap E.CoordinateRing E.FunctionField (CoordinateRing.XClass E x₀) ≠ 0 :=
        map_ne_zero_K E (CoordinateRing.XClass_ne_zero x₀)
      have hD_ord : (valFin E v).ord D_K = 1 := by
        have h1 : D_K = -algebraMap E.CoordinateRing E.FunctionField (CoordinateRing.XClass E x₀) +
            algebraMap E.CoordinateRing E.FunctionField (CoordinateRing.XClass E x₀) ^ q := by
          rw [hDK_simp]; ring
        rw [h1]
        have hlt : (valFin E v).ord (-algebraMap E.CoordinateRing E.FunctionField
            (CoordinateRing.XClass E x₀)) <
            (valFin E v).ord (algebraMap E.CoordinateRing E.FunctionField
              (CoordinateRing.XClass E x₀) ^ q) := by
          rw [(valFin E v).ord_neg, (valFin E v).ord_pow hXK_ne q]
          change ordFin E v _ < q * ordFin E v _
          rw [hX1]; omega
        have h := (valFin E v).ord_add_eq_left (neg_ne_zero.mpr hXK_ne) (pow_ne_zero q hXK_ne) hlt
        rw [h.2, (valFin E v).ord_neg]; exact hX1
      have hev_N : evalPoint E hns.1 N_R = 0 := by
        unfold N_R
        rw [map_add, map_add, map_add, map_pow, map_mul,
          AlgHom.commutes, AlgHom.commutes]
        change evalPoint E hns.1 (yR E) ^ q + evalPoint E hns.1 (yR E) +
          E.a₁ * evalPoint E hns.1 (xR E) + E.a₃ = 0
        unfold xR yR
        rw [evalPoint_X, evalPoint_Y, hyq_neg]
        unfold Affine.negY; ring
      have hN_le1 : (valFin E v).leOrd 1 N_K := hleOrd1_of_eval_eq N_R hev_N
      have hL_le0 : (valFin E v).leOrd 0 L :=
        (valFin E v).leOrd_div_of_mul hDK_ne (by unfold L; rw [mul_div_cancel₀ _ hDK_ne])
          (by simpa [hD_ord] using hN_le1)
      exact hpole_of_le0 hL_le0
  · rw [if_neg (fun h ↦ hx0 h.1)]
    have hev_D : evalPoint E hns.1 D_R ≠ 0 := by
      unfold D_R
      rw [map_sub, map_pow]
      change evalPoint E hns.1 (xR E) ^ q - evalPoint E hns.1 (xR E) ≠ 0
      unfold xR
      rw [evalPoint_X]
      exact sub_ne_zero.mpr hx0
    obtain ⟨_, hD_ord⟩ := hord_eq_zero_of_eval_ne D_R hev_D
    have hD_ord' : (valFin E v).ord D_K = 0 := hD_ord
    have hN_le0 : (valFin E v).leOrd 0 N_K := leOrd_fin_algebraMap E v N_R
    have hL_le0 : (valFin E v).leOrd 0 L :=
      (valFin E v).leOrd_div_of_mul hDK_ne (by unfold L; rw [mul_div_cancel₀ _ hDK_ne])
        (by simpa [hD_ord'] using hN_le0)
    exact hpole_of_le0 hL_le0

theorem hasse_theorem (F : Type) [Field F] [Finite F] (W : WeierstrassCurve F) [W.IsElliptic] :
    |(Nat.card F : ℝ) + 1 - (Nat.card W.toAffine.Point : ℝ)| ≤ 2 * Real.sqrt (Nat.card F) := by
  classical
  have _ : Fintype F := Fintype.ofFinite F
  let Ω := AlgebraicClosure F
  let E : WeierstrassCurve.Affine Ω := (W.baseChange Ω).toAffine
  have hE_Δ : E.Δ = algebraMap F Ω W.Δ := by
    change (W.baseChange Ω).Δ = algebraMap F Ω W.Δ
    unfold WeierstrassCurve.Δ WeierstrassCurve.b₂ WeierstrassCurve.b₄
      WeierstrassCurve.b₆ WeierstrassCurve.b₈
    simp only [map_add, map_sub, map_neg, map_mul, map_pow, map_ofNat]
    rfl
  have _ : E.IsElliptic := ⟨by rw [hE_Δ]; exact W.isUnit_Δ.map (algebraMap F Ω)⟩
  set p := ringChar F
  have _ : CharP F p := ringChar.charP F
  obtain ⟨n, hp_prime, hcard_eq⟩ := FiniteField.card F p
  have _ : Fact (Nat.Prime p) := ⟨hp_prime⟩
  have _ : CharP Ω p := charP_of_injective_algebraMap (algebraMap F Ω).injective p
  have _ : CharP E.CoordinateRing p :=
    charP_of_injective_algebraMap (algebraMap Ω E.CoordinateRing).injective p
  have _ : CharP E.FunctionField p :=
    charP_of_injective_algebraMap (algebraMap Ω E.FunctionField).injective p
  set q : ℕ := Fintype.card F
  have hq_nat : Nat.card F = q := Nat.card_eq_fintype_card
  have hq_ge : 2 ≤ q := Fintype.one_lt_card
  have hadd_q : ∀ {R : Type} [CommRing R] [CharP R p] (x y : R), (x + y) ^ q = x ^ q + y ^ q := by
    intro R _ _ x y; rw [hcard_eq]; exact add_pow_char_pow x y p n
  have hsub_q : ∀ x y : E.CoordinateRing, (x - y) ^ q = x ^ q - y ^ q := by
    intro x y; rw [hcard_eq]; exact sub_pow_prime_pow n x y
  have hcoeff_Ω : ∀ c : F, (algebraMap F Ω c) ^ q = algebraMap F Ω c := fun c ↦ by
    rw [← map_pow, FiniteField.pow_card]
  have ha1_q : E.a₁ ^ q = E.a₁ := hcoeff_Ω W.a₁
  have ha2_q : E.a₂ ^ q = E.a₂ := hcoeff_Ω W.a₂
  have ha3_q : E.a₃ ^ q = E.a₃ := hcoeff_Ω W.a₃
  have ha4_q : E.a₄ ^ q = E.a₄ := hcoeff_Ω W.a₄
  have ha6_q : E.a₆ ^ q = E.a₆ := hcoeff_Ω W.a₆
  have hEq_frob_Ω : ∀ {x₀ y₀ : Ω}, E.Equation x₀ y₀ → E.Equation (x₀ ^ q) (y₀ ^ q) := by
    intro x₀ y₀ h
    rw [Affine.equation_iff] at h ⊢
    have hq' := congrArg (· ^ q) h
    simp only [hadd_q, mul_pow, ha1_q, ha2_q, ha3_q, ha4_q, ha6_q] at hq'
    have hpow2 : ∀ u : Ω, (u ^ 2) ^ q = (u ^ q) ^ 2 := fun u ↦ by rw [← pow_mul, mul_comm 2 q, pow_mul]
    have hpow3 : ∀ u : Ω, (u ^ 3) ^ q = (u ^ q) ^ 3 := fun u ↦ by rw [← pow_mul, mul_comm 3 q, pow_mul]
    rwa [hpow2, hpow2, hpow3] at hq'
  have hQ_eq : (E.baseChange E.FunctionField).Equation (xK E ^ q) (yK E ^ q) := by
    rw [Affine.equation_iff]
    have h := (Affine.equation_iff (xK E) (yK E)).mp (generic_equation_K E)
    have hq' := congrArg (· ^ q) h
    have hK_a : ∀ c : Ω, c ^ q = c → (algebraMap Ω E.FunctionField c) ^ q =
        algebraMap Ω E.FunctionField c := fun c hc ↦ by rw [← map_pow, hc]
    have ha1K : (E.baseChange E.FunctionField).a₁ ^ q = (E.baseChange E.FunctionField).a₁ :=
      hK_a E.a₁ ha1_q
    have ha2K : (E.baseChange E.FunctionField).a₂ ^ q = (E.baseChange E.FunctionField).a₂ :=
      hK_a E.a₂ ha2_q
    have ha3K : (E.baseChange E.FunctionField).a₃ ^ q = (E.baseChange E.FunctionField).a₃ :=
      hK_a E.a₃ ha3_q
    have ha4K : (E.baseChange E.FunctionField).a₄ ^ q = (E.baseChange E.FunctionField).a₄ :=
      hK_a E.a₄ ha4_q
    have ha6K : (E.baseChange E.FunctionField).a₆ ^ q = (E.baseChange E.FunctionField).a₆ :=
      hK_a E.a₆ ha6_q
    simp only [hadd_q, mul_pow, ha1K, ha2K, ha3K, ha4K, ha6K] at hq'
    have hpow2 : ∀ u : E.FunctionField, (u ^ 2) ^ q = (u ^ q) ^ 2 := fun u ↦ by
      rw [← pow_mul, mul_comm 2 q, pow_mul]
    have hpow3 : ∀ u : E.FunctionField, (u ^ 3) ^ q = (u ^ q) ^ 3 := fun u ↦ by
      rw [← pow_mul, mul_comm 3 q, pow_mul]
    rwa [hpow2, hpow2, hpow3] at hq'
  have hQ_ns : (E.baseChange E.FunctionField).Nonsingular (xK E ^ q) (yK E ^ q) :=
    (Affine.equation_iff_nonsingular_of_Δ_ne_zero (ord_baseChange_Δ E (valInf E)).1).mp hQ_eq
  let P : (E.baseChange E.FunctionField).Point :=
    Affine.Point.some (xK E) (yK E) (generic_nonsingular_K E)
  let Q : (E.baseChange E.FunctionField).Point :=
    Affine.Point.some (xK E ^ q) (yK E ^ q) hQ_ns
  have hP_ht : ptH E P = 2 := by
    have h := ptH_generic_pow E 1 le_rfl (by simpa only [pow_one] using generic_nonsingular_K E)
    simpa only [pow_one, mul_one] using h
  have hQ_ht : ptH E Q = 2 * q :=
    ptH_generic_pow E q (by omega) hQ_ns
  have hxq_ne : xK E ^ q ≠ xK E := by
    intro heq
    have h1 := congrArg (ordInf E) heq
    rw [ordInf_pow E (xK_ne_zero E) q, ordInf_xK E] at h1
    omega
  set xMinus := (E.baseChange E.FunctionField).addX (xK E ^ q) (xK E)
      ((E.baseChange E.FunctionField).slope (xK E ^ q) (xK E) (yK E ^ q)
        ((E.baseChange E.FunctionField).negY (xK E) (yK E)))
  have hQP_htInt : ptHInt E (Q - P) = poleDeg E xMinus := by
    change ptHInt E (Q + -P) = poleDeg E xMinus
    dsimp only [Q, P]
    rw [Affine.Point.neg_some, Affine.Point.add_of_X_ne hxq_ne]
    rfl
  have hinf_xMinus : (valInf E).pole xMinus = 2 :=
    valInf_pole_xMinus E hq_ge hQ_eq
  have hFin_pt : Finite W.toAffine.Point := by
    let f : W.toAffine.Point → Option (F × F)
      | .zero => none
      | .some x y _ => some (x, y)
    have hf : Function.Injective f := by
      intro P₁ P₂ h
      cases P₁ with
      | zero => cases P₂ with | zero => rfl | some _ _ _ => simp [f] at h
      | some x₁ y₁ h₁ =>
        cases P₂ with
        | zero => simp [f] at h
        | some x₂ y₂ h₂ =>
          simp only [f, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩; rfl
    exact Finite.of_injective f hf
  have _ : Fintype W.toAffine.Point := Fintype.ofFinite W.toAffine.Point
  let embedPt : {P : W.toAffine.Point // P ≠ 0} → HeightOneSpectrum E.CoordinateRing := fun P ↦
    match hP : P.1 with
    | .zero => absurd hP P.2
    | .some x y h =>
      have hEqΩ : E.Equation (algebraMap F Ω x) (algebraMap F Ω y) := by
        rw [Affine.equation_iff]
        have h1 := congrArg (algebraMap F Ω) ((Affine.equation_iff x y).mp h.1)
        simp only [map_add, map_mul, map_pow] at h1
        exact h1
      { asIdeal := CoordinateRing.XYIdeal E (algebraMap F Ω x) (C (algebraMap F Ω y))
        isPrime := (XYIdeal_isMaximal E hEqΩ).isPrime
        ne_bot := fun hbot ↦ by
          have hmem : CoordinateRing.XClass E (algebraMap F Ω x) ∈ (⊥ : Ideal E.CoordinateRing) := by
            rw [← hbot]; exact Ideal.subset_span (Set.mem_insert _ _)
          exact CoordinateRing.XClass_ne_zero (algebraMap F Ω x) (Ideal.mem_bot.mp hmem) }
  have hembed_inj : Function.Injective embedPt := by
    rintro ⟨P₁, hP₁⟩ ⟨P₂, hP₂⟩ heq
    cases P₁ with
    | zero => exact absurd rfl hP₁
    | some x₁ y₁ h₁ =>
      cases P₂ with
      | zero => exact absurd rfl hP₂
      | some x₂ y₂ h₂ =>
        have hEqΩ1 : E.Equation (algebraMap F Ω x₁) (algebraMap F Ω y₁) := by
          rw [Affine.equation_iff]
          have h := congrArg (algebraMap F Ω) ((Affine.equation_iff x₁ y₁).mp h₁.1)
          simp only [map_add, map_mul, map_pow] at h; exact h
        have hEqΩ2 : E.Equation (algebraMap F Ω x₂) (algebraMap F Ω y₂) := by
          rw [Affine.equation_iff]
          have h := congrArg (algebraMap F Ω) ((Affine.equation_iff x₂ y₂).mp h₂.1)
          simp only [map_add, map_mul, map_pow] at h; exact h
        have hideal : CoordinateRing.XYIdeal E (algebraMap F Ω x₁) (C (algebraMap F Ω y₁)) =
            CoordinateRing.XYIdeal E (algebraMap F Ω x₂) (C (algebraMap F Ω y₂)) :=
          congrArg HeightOneSpectrum.asIdeal heq
        obtain ⟨hx, hy⟩ := XYIdeal_injective E hEqΩ1 hEqΩ2 hideal
        have hx' : x₁ = x₂ := (algebraMap F Ω).injective hx
        have hy' : y₁ = y₂ := (algebraMap F Ω).injective hy
        subst hx'; subst hy'; rfl
  let S_fix : Finset (HeightOneSpectrum E.CoordinateRing) := Finset.univ.image embedPt
  have hval_S_fix : ∀ v : HeightOneSpectrum E.CoordinateRing,
      (valFin E v).pole xMinus = if v ∈ S_fix then 2 else 0 := by
    intro v
    have _ : v.asIdeal.IsPrime := v.isPrime
    obtain ⟨x₀, y₀, hns, hv⟩ := prime_ideal_eq_XYIdeal E v.asIdeal v.ne_bot
    rw [valFin_pole_xMinus E hq_ge hsub_q hEq_frob_Ω v hns hv]
    have hiff : (x₀ ^ q = x₀ ∧ y₀ ^ q = y₀) ↔ v ∈ S_fix := by
      constructor
      · rintro ⟨hx0, hy0⟩
        obtain ⟨x, rfl⟩ := (mem_range_iff_pow_card_eq F x₀).mp hx0
        obtain ⟨y, rfl⟩ := (mem_range_iff_pow_card_eq F y₀).mp hy0
        have hEqF : W.toAffine.Equation x y := by
          rw [Affine.equation_iff]
          apply (algebraMap F Ω).injective
          have h := (Affine.equation_iff (algebraMap F Ω x) (algebraMap F Ω y)).mp hns.1
          simp only [map_add, map_mul, map_pow]
          exact h
        have hnsF : W.toAffine.Nonsingular x y :=
          (Affine.equation_iff_nonsingular_of_Δ_ne_zero W.isUnit_Δ.ne_zero).mp hEqF
        have hne0 : Affine.Point.some x y hnsF ≠ (0 : W.toAffine.Point) := by
          intro h0; cases h0
        refine Finset.mem_image.mpr ⟨⟨Affine.Point.some x y hnsF, hne0⟩, Finset.mem_univ _, ?_⟩
        ext : 1
        exact hv.symm
      · intro hmem
        obtain ⟨⟨P', hP'⟩, _, hv_eq⟩ := Finset.mem_image.mp hmem
        cases P' with
        | zero => exact absurd rfl hP'
        | some x y h =>
          have hEqΩ : E.Equation (algebraMap F Ω x) (algebraMap F Ω y) := by
            rw [Affine.equation_iff]
            have h1 := congrArg (algebraMap F Ω) ((Affine.equation_iff x y).mp h.1)
            simp only [map_add, map_mul, map_pow] at h1; exact h1
          have hideal : CoordinateRing.XYIdeal E (algebraMap F Ω x) (C (algebraMap F Ω y)) =
              CoordinateRing.XYIdeal E x₀ (C y₀) := by
            rw [← hv]; exact congrArg HeightOneSpectrum.asIdeal hv_eq
          obtain ⟨rfl, rfl⟩ := XYIdeal_injective E hEqΩ hns.1 hideal
          exact ⟨hcoeff_Ω x, hcoeff_Ω y⟩
    by_cases h : x₀ ^ q = x₀ ∧ y₀ ^ q = y₀
    · rw [if_pos h, if_pos (hiff.mp h)]
    · rw [if_neg h, if_neg (mt hiff.mpr h)]
  have hsum_fin : (∑ᶠ v : HeightOneSpectrum E.CoordinateRing, (valFin E v).pole xMinus) =
      2 * (S_fix.card : ℤ) := by
    rw [finsum_eq_sum_of_support_subset _ (fun v hv ↦ by
      simp only [Function.mem_support, ne_eq, hval_S_fix v] at hv
      by_contra hnot
      have hnot' : v ∉ S_fix := hnot
      rw [if_neg hnot'] at hv
      exact hv rfl)]
    rw [Finset.sum_congr rfl fun v hv ↦ by rw [hval_S_fix v, if_pos hv]]
    simp only [Finset.sum_const, smul_eq_mul]
    ring
  have hcard_pts : S_fix.card + 1 = Nat.card W.toAffine.Point := by
    have h1 : S_fix.card = Fintype.card {P : W.toAffine.Point // P ≠ 0} := by
      rw [Finset.card_image_of_injective _ hembed_inj, Finset.card_univ]
    have eOpt : W.toAffine.Point ≃ Option {P : W.toAffine.Point // P ≠ 0} :=
      { toFun := fun P ↦ if h : P = 0 then none else some ⟨P, h⟩
        invFun := fun o ↦ match o with | none => 0 | some P => P.1
        left_inv := fun P ↦ by by_cases h : P = 0 <;> simp [h]
        right_inv := fun o ↦ by cases o with | none => simp | some P => simp [P.2] }
    rw [h1, Nat.card_eq_fintype_card, Fintype.card_congr eOpt, Fintype.card_option]
  have hQP_ht : ptH E (Q - P) = 2 * Nat.card W.toAffine.Point := by
    have hcoe := ptH_coe E (Q - P)
    rw [hQP_htInt] at hcoe
    unfold poleDeg at hcoe
    rw [hsum_fin, hinf_xMinus] at hcoe
    have hcard_z : (S_fix.card : ℤ) + 1 = (Nat.card W.toAffine.Point : ℤ) := by
      exact_mod_cast hcard_pts
    have h2 : (ptH E (Q - P) : ℤ) = 2 * (Nat.card W.toAffine.Point : ℤ) := by omega
    exact_mod_cast h2
  have h0 : ptH E 0 = 0 := by unfold ptH; rw [ptHInt_zero]; rfl
  have hneg : ∀ R : (E.baseChange E.FunctionField).Point, ptH E (-R) = ptH E R := fun R ↦ by
    unfold ptH; rw [ptHInt_neg]
  rw [hq_nat]
  exact hasse_of_quad_form (ptH E) h0 hneg (ptH_parallelogram E) P Q q
    (Nat.card W.toAffine.Point) hP_ht hQ_ht hQP_ht

end FiniteFieldFrobenius

end HasseProof

end

end HasseTheorem

-- ============================================================================
-- Section 4b: Characteristic polynomial of Frobenius on E(AlgebraicClosure (ZMod p))
-- ============================================================================

namespace Mod5Sec4

open WeierstrassCurve WeierstrassCurve.Affine Polynomial IsDedekindDomain HasseTheorem Mod5Sec3b
open scoped Classical

noncomputable section

section QuadFormThree

/-- Extension of `quad_form_of_parallelogram` to 3 elements `a • P + b • Q + c • R`. -/
theorem quad_form_three {G : Type*} [AddCommGroup G] (h : G → ℕ)
    (h0 : h 0 = 0)
    (hneg : ∀ P, h (-P) = h P)
    (hpar : ∀ P Q, h (P + Q) + h (P - Q) = 2 * h P + 2 * h Q)
    (P Q R : G) (a b c : ℤ) :
    (h (a • P + b • Q + c • R) : ℤ) =
      a ^ 2 * (h P : ℤ) + b ^ 2 * (h Q : ℤ) + c ^ 2 * (h R : ℤ) +
      a * b * ((h P : ℤ) + (h Q : ℤ) - (h (Q - P) : ℤ)) +
      a * c * ((h P : ℤ) + (h R : ℤ) - (h (R - P) : ℤ)) +
      b * c * ((h Q : ℤ) + (h R : ℤ) - (h (R - Q) : ℤ)) := by
  let B : G → G → ℤ := fun x y ↦ (h x : ℤ) + (h y : ℤ) - (h (x - y) : ℤ)
  have hpar_z : ∀ x y : G, (h (x + y) : ℤ) + (h (x - y) : ℤ) = 2 * (h x : ℤ) + 2 * (h y : ℤ) :=
    fun x y ↦ by exact_mod_cast hpar x y
  have hB_symm : ∀ x y : G, B x y = B y x := fun x y ↦ by
    dsimp only [B]
    have h1 : x - y = -(y - x) := by abel
    rw [h1, hneg]; ring
  have hB_add : ∀ x y z : G, B (x + y) z = B x z + B y z := fun x y z ↦ by
    dsimp only [B]
    have h2 := hpar_z (x - z) y
    have h3 := hpar_z (y - z) x
    have h4 := hpar_z x y
    have h5 := hpar_z (x - y) z
    have e1 : x - z + y = x + y - z := by abel
    have e2 : y - z + x = x + y - z := by abel
    have e3 : x - z - y = x - y - z := by abel
    have e4 : y - z - x = -(x - y + z) := by abel
    rw [e1, e3] at h2
    rw [e2, e4, hneg] at h3
    linarith
  have hB_zero : ∀ z : G, B 0 z = 0 := fun z ↦ by
    dsimp only [B]; rw [h0, zero_sub, hneg]; simp
  let B_hom : G → (G →+ ℤ) := fun z ↦
    { toFun := fun x ↦ B x z
      map_zero' := hB_zero z
      map_add' := fun x y ↦ hB_add x y z }
  have hB_zsmul : ∀ (k : ℤ) (x z : G), B (k • x) z = k * B x z := fun k x z ↦ by
    simpa [B_hom, zsmul_eq_mul] using map_zsmul (B_hom z) k x
  have h1 := quad_form_of_parallelogram h h0 hneg hpar (a • P + b • Q) R 1 c
  rw [one_smul] at h1
  have h2 := quad_form_of_parallelogram h h0 hneg hpar P Q a b
  have hBR : (h (a • P + b • Q) : ℤ) + (h R : ℤ) - (h (R - (a • P + b • Q)) : ℤ) =
      B (a • P + b • Q) R := by
    dsimp only [B]
    have e : R - (a • P + b • Q) = -((a • P + b • Q) - R) := by abel
    rw [e, hneg]
  rw [hBR, hB_add, hB_zsmul, hB_zsmul, h2] at h1
  have hBPR : B P R = (h P : ℤ) + (h R : ℤ) - (h (R - P) : ℤ) := by
    dsimp only [B]
    have e : P - R = -(R - P) := by abel
    rw [e, hneg]
  have hBQR : B Q R = (h Q : ℤ) + (h R : ℤ) - (h (R - Q) : ℤ) := by
    dsimp only [B]
    have e : Q - R = -(R - Q) := by abel
    rw [e, hneg]
  rw [hBPR, hBQR] at h1
  linarith

end QuadFormThree

section FrobHeight

variable {p : ℕ} [hpFact : Fact p.Prime]

private lemma frob_iter_some (W : WeierstrassCurve (ZMod p)) (k : ℕ)
    {x y : AlgebraicClosure (ZMod p)}
    (h : (W.toAffine.baseChange (AlgebraicClosure (ZMod p))).Nonsingular x y) :
    ∃ h' : (W.toAffine.baseChange (AlgebraicClosure (ZMod p))).Nonsingular (x ^ (p ^ k)) (y ^ (p ^ k)),
      (frobPtHom W)^[k] (Affine.Point.some x y h) = Affine.Point.some (x ^ (p ^ k)) (y ^ (p ^ k)) h' := by
  induction k with
  | zero =>
    refine ⟨by simpa using h, ?_⟩
    simp
  | succ k ih =>
    obtain ⟨h', hh'⟩ := ih
    rw [Function.iterate_succ_apply', hh', frobPtHom_some]
    refine ⟨?_, ?_⟩
    · have hp1 : x ^ p ^ (k + 1) = (x ^ p ^ k) ^ p := by rw [pow_succ, pow_mul]
      have hp2 : y ^ p ^ (k + 1) = (y ^ p ^ k) ^ p := by rw [pow_succ, pow_mul]
      rw [hp1, hp2]
      exact ((W.toAffine).baseChange_nonsingular (frobAlgHom p).injective _ _).mpr h'
    · have hp1 : x ^ p ^ (k + 1) = (x ^ p ^ k) ^ p := by rw [pow_succ, pow_mul]
      have hp2 : y ^ p ^ (k + 1) = (y ^ p ^ k) ^ p := by rw [pow_succ, pow_mul]
      congr 1 <;> [exact hp1.symm; exact hp2.symm]

private lemma frob_iter_zero (W : WeierstrassCurve (ZMod p)) (k : ℕ) :
    (frobPtHom W)^[k] 0 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, map_zero]

private lemma baseChange_isElliptic_algClosure (W : WeierstrassCurve (ZMod p)) [W.IsElliptic] :
    (W.toAffine.baseChange (AlgebraicClosure (ZMod p))).IsElliptic := by
  change (W.map (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)))).IsElliptic
  rw [WeierstrassCurve.isElliptic_iff, WeierstrassCurve.map_Δ]
  exact W.isUnit_Δ.map _

private lemma generic_frob_eq (W : WeierstrassCurve (ZMod p)) [W.IsElliptic] (k : ℕ) :
    let Ω := AlgebraicClosure (ZMod p)
    let E : WeierstrassCurve.Affine Ω := W.toAffine.baseChange Ω
    have _ : E.IsElliptic := baseChange_isElliptic_algClosure W
    (E.baseChange E.FunctionField).Equation (xK E ^ (p ^ k)) (yK E ^ (p ^ k)) ∧
    (E.baseChange E.FunctionField).Nonsingular (xK E ^ (p ^ k)) (yK E ^ (p ^ k)) := by
  let Ω := AlgebraicClosure (ZMod p)
  let E : WeierstrassCurve.Affine Ω := W.toAffine.baseChange Ω
  have _ : E.IsElliptic := baseChange_isElliptic_algClosure W
  have _ : CharP Ω p := charP_of_injective_algebraMap (algebraMap (ZMod p) Ω).injective p
  have _ : CharP E.CoordinateRing p :=
    charP_of_injective_algebraMap (algebraMap Ω E.CoordinateRing).injective p
  have _ : CharP E.FunctionField p :=
    charP_of_injective_algebraMap (algebraMap Ω E.FunctionField).injective p
  have hcoeff_Ω : ∀ c : ZMod p, (algebraMap (ZMod p) Ω c) ^ (p ^ k) = algebraMap (ZMod p) Ω c := by
    intro c
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, pow_mul, ih, ← map_pow, ZMod.pow_card]
  have hK_a : ∀ c : ZMod p,
      (algebraMap Ω E.FunctionField (algebraMap (ZMod p) Ω c)) ^ (p ^ k) =
        algebraMap Ω E.FunctionField (algebraMap (ZMod p) Ω c) := fun c ↦ by
    rw [← map_pow, hcoeff_Ω c]
  have hEq : (E.baseChange E.FunctionField).Equation (xK E ^ (p ^ k)) (yK E ^ (p ^ k)) := by
    rw [Affine.equation_iff]
    have h := (Affine.equation_iff (xK E) (yK E)).mp (generic_equation_K E)
    have hq := congrArg (· ^ (p ^ k)) h
    have hadd : ∀ u w : E.FunctionField, (u + w) ^ (p ^ k) = u ^ (p ^ k) + w ^ (p ^ k) :=
      fun u w ↦ add_pow_char_pow u w p k
    have ha1 : (E.baseChange E.FunctionField).a₁ ^ (p ^ k) = (E.baseChange E.FunctionField).a₁ := hK_a W.a₁
    have ha2 : (E.baseChange E.FunctionField).a₂ ^ (p ^ k) = (E.baseChange E.FunctionField).a₂ := hK_a W.a₂
    have ha3 : (E.baseChange E.FunctionField).a₃ ^ (p ^ k) = (E.baseChange E.FunctionField).a₃ := hK_a W.a₃
    have ha4 : (E.baseChange E.FunctionField).a₄ ^ (p ^ k) = (E.baseChange E.FunctionField).a₄ := hK_a W.a₄
    have ha6 : (E.baseChange E.FunctionField).a₆ ^ (p ^ k) = (E.baseChange E.FunctionField).a₆ := hK_a W.a₆
    simp only [hadd, mul_pow, ha1, ha2, ha3, ha4, ha6] at hq
    have hpow2 : ∀ u : E.FunctionField, (u ^ 2) ^ (p ^ k) = (u ^ (p ^ k)) ^ 2 := fun u ↦ by
      rw [← pow_mul, mul_comm 2 _, pow_mul]
    have hpow3 : ∀ u : E.FunctionField, (u ^ 3) ^ (p ^ k) = (u ^ (p ^ k)) ^ 3 := fun u ↦ by
      rw [← pow_mul, mul_comm 3 _, pow_mul]
    rwa [hpow2, hpow2, hpow3] at hq
  exact ⟨hEq, (Affine.equation_iff_nonsingular_of_Δ_ne_zero (ord_baseChange_Δ E (valInf E)).1).mp hEq⟩

/-- For `q = p^k` (`k ≥ 1`), the fixed-point set `{P₀ : E(Ω) // π^k P₀ = P₀}` is finite and
    `ptH E (Q_k - P) = 2 * Nat.card {P₀ : E(Ω) // π^k P₀ = P₀}`. -/
lemma ptH_frob_sub_generic_eq (W : WeierstrassCurve (ZMod p)) [W.IsElliptic]
    {k : ℕ} (hk : 1 ≤ k) :
    let Ω := AlgebraicClosure (ZMod p)
    let E : WeierstrassCurve.Affine Ω := W.toAffine.baseChange Ω
    have _ : E.IsElliptic := baseChange_isElliptic_algClosure W
    let P : (E.baseChange E.FunctionField).Point :=
      Affine.Point.some (xK E) (yK E) (generic_nonsingular_K E)
    let Qk : (E.baseChange E.FunctionField).Point :=
      Affine.Point.some (xK E ^ (p ^ k)) (yK E ^ (p ^ k)) (generic_frob_eq W k).2
    Finite {P₀ : E.Point // (frobPtHom W)^[k] P₀ = P₀} ∧
    ptH E (Qk - P) = 2 * Nat.card {P₀ : E.Point // (frobPtHom W)^[k] P₀ = P₀} := by
  have hp : p.Prime := hpFact.out
  let Ω := AlgebraicClosure (ZMod p)
  let E : WeierstrassCurve.Affine Ω := W.toAffine.baseChange Ω
  have _ : E.IsElliptic := baseChange_isElliptic_algClosure W
  have _ : CharP Ω p := charP_of_injective_algebraMap (algebraMap (ZMod p) Ω).injective p
  have _ : CharP E.CoordinateRing p :=
    charP_of_injective_algebraMap (algebraMap Ω E.CoordinateRing).injective p
  have _ : CharP E.FunctionField p :=
    charP_of_injective_algebraMap (algebraMap Ω E.FunctionField).injective p
  set q := p ^ k
  have hq_ge : 2 ≤ q := by
    calc 2 ≤ p := hp.two_le
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ k := Nat.pow_le_pow_right hp.pos hk
  have hsub_q : ∀ x y : E.CoordinateRing, (x - y) ^ q = x ^ q - y ^ q :=
    fun x y ↦ sub_pow_prime_pow k x y
  have hcoeff_Ω : ∀ c : ZMod p, (algebraMap (ZMod p) Ω c) ^ q = algebraMap (ZMod p) Ω c := by
    intro c
    have hpow : ∀ n : ℕ, (algebraMap (ZMod p) Ω c) ^ (p ^ n) = algebraMap (ZMod p) Ω c := by
      intro n
      induction n with
      | zero => simp
      | succ m ih => rw [pow_succ, pow_mul, ih, ← map_pow, ZMod.pow_card]
    exact hpow k
  have hEq_frob_Ω : ∀ {x₀ y₀ : Ω}, E.Equation x₀ y₀ → E.Equation (x₀ ^ q) (y₀ ^ q) := by
    intro x₀ y₀ h
    rw [Affine.equation_iff] at h ⊢
    have hq' := congrArg (· ^ q) h
    have hadd : ∀ u w : Ω, (u + w) ^ q = u ^ q + w ^ q := fun u w ↦ add_pow_char_pow u w p k
    have ha1 : E.a₁ ^ q = E.a₁ := hcoeff_Ω W.a₁
    have ha2 : E.a₂ ^ q = E.a₂ := hcoeff_Ω W.a₂
    have ha3 : E.a₃ ^ q = E.a₃ := hcoeff_Ω W.a₃
    have ha4 : E.a₄ ^ q = E.a₄ := hcoeff_Ω W.a₄
    have ha6 : E.a₆ ^ q = E.a₆ := hcoeff_Ω W.a₆
    simp only [hadd, mul_pow, ha1, ha2, ha3, ha4, ha6] at hq'
    have hpow2 : ∀ u : Ω, (u ^ 2) ^ q = (u ^ q) ^ 2 := fun u ↦ by rw [← pow_mul, mul_comm 2 q, pow_mul]
    have hpow3 : ∀ u : Ω, (u ^ 3) ^ q = (u ^ q) ^ 3 := fun u ↦ by rw [← pow_mul, mul_comm 3 q, pow_mul]
    rwa [hpow2, hpow2, hpow3] at hq'
  have hFix_fin : Finite {P₀ : E.Point // (frobPtHom W)^[k] P₀ = P₀} := by
    have hpoly_ne : (X ^ q - X : Polynomial Ω) ≠ 0 := by
      intro h0
      have h1 := congrArg (fun f : Polynomial Ω ↦ f.coeff q) h0
      rw [coeff_sub, coeff_X_pow, if_pos rfl, coeff_X, if_neg (by omega), sub_zero, coeff_zero] at h1
      exact one_ne_zero h1
    let Rq := (X ^ q - X : Polynomial Ω).roots.toFinset
    let f : {P₀ : E.Point // (frobPtHom W)^[k] P₀ = P₀} → Option (Rq × Rq) := fun P₀ ↦
      match hP : P₀.1 with
      | .zero => none
      | .some x y h =>
        have hxy : x ^ q = x ∧ y ^ q = y := by
          obtain ⟨h', hh'⟩ := frob_iter_some W k h
          have heq : Affine.Point.some (x ^ q) (y ^ q) h' = Affine.Point.some x y h := by
            rw [← hh', ← hP]; exact P₀.2
          injection heq with hx hy
          exact ⟨hx, hy⟩
        some (⟨x, Multiset.mem_toFinset.mpr ((mem_roots hpoly_ne).mpr (by
            simp [IsRoot.def, hxy.1]))⟩,
          ⟨y, Multiset.mem_toFinset.mpr ((mem_roots hpoly_ne).mpr (by
            simp [IsRoot.def, hxy.2]))⟩)
    have hf_inj : Function.Injective f := by
      rintro ⟨P₁, hP₁⟩ ⟨P₂, hP₂⟩ h
      apply Subtype.ext
      cases P₁ with
      | zero =>
        cases P₂ with
        | zero => rfl
        | some x₂ y₂ h₂ => simp [f] at h
      | some x₁ y₁ h₁ =>
        cases P₂ with
        | zero => simp [f] at h
        | some x₂ y₂ h₂ =>
          simp only [f, Option.some.injEq, Prod.mk.injEq, Subtype.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩; rfl
    exact Finite.of_injective f hf_inj
  refine ⟨hFix_fin, ?_⟩
  let _ : Fintype {P₀ : E.Point // (frobPtHom W)^[k] P₀ = P₀} := Fintype.ofFinite _
  let _ : IsDedekindDomain E.CoordinateRing := isDedekindDomain_coordinateRing E
  let P : (E.baseChange E.FunctionField).Point :=
    Affine.Point.some (xK E) (yK E) (generic_nonsingular_K E)
  let Qk : (E.baseChange E.FunctionField).Point :=
    Affine.Point.some (xK E ^ q) (yK E ^ q) (generic_frob_eq W k).2
  have hxq_ne : xK E ^ q ≠ xK E := by
    intro heq
    have h1 := congrArg (ordInf E) heq
    rw [ordInf_pow E (xK_ne_zero E) q, ordInf_xK E] at h1
    omega
  set xMinus := (E.baseChange E.FunctionField).addX (xK E ^ q) (xK E)
      ((E.baseChange E.FunctionField).slope (xK E ^ q) (xK E) (yK E ^ q)
        ((E.baseChange E.FunctionField).negY (xK E) (yK E)))
  have hQP_htInt : ptHInt E (Qk - P) = poleDeg E xMinus := by
    change ptHInt E (Qk + -P) = poleDeg E xMinus
    dsimp only [Qk, P]
    rw [Affine.Point.neg_some, Affine.Point.add_of_X_ne hxq_ne]
    rfl
  have hinf_xMinus : (valInf E).pole xMinus = 2 :=
    valInf_pole_xMinus E hq_ge (generic_frob_eq W k).1
  let FixNe0 := {P₀ : {P₀ : E.Point // (frobPtHom W)^[k] P₀ = P₀} // P₀.1 ≠ 0}
  let embedPt : FixNe0 → HeightOneSpectrum E.CoordinateRing := fun P₀ ↦
    match hP : P₀.1.1 with
    | .zero => absurd hP P₀.2
    | .some x y h =>
      { asIdeal := CoordinateRing.XYIdeal E x (C y)
        isPrime := (XYIdeal_isMaximal E h.1).isPrime
        ne_bot := fun hbot ↦ by
          have hmem : CoordinateRing.XClass E x ∈ (⊥ : Ideal E.CoordinateRing) := by
            rw [← hbot]; exact Ideal.subset_span (Set.mem_insert _ _)
          exact CoordinateRing.XClass_ne_zero x (Ideal.mem_bot.mp hmem) }
  have hembed_inj : Function.Injective embedPt := by
    rintro ⟨⟨P₁, hP₁⟩, hne₁⟩ ⟨⟨P₂, hP₂⟩, hne₂⟩ heq
    cases P₁ with
    | zero => exact absurd rfl hne₁
    | some x₁ y₁ h₁ =>
      cases P₂ with
      | zero => exact absurd rfl hne₂
      | some x₂ y₂ h₂ =>
        have hideal : CoordinateRing.XYIdeal E x₁ (C y₁) = CoordinateRing.XYIdeal E x₂ (C y₂) :=
          congrArg HeightOneSpectrum.asIdeal heq
        obtain ⟨rfl, rfl⟩ := XYIdeal_injective E h₁.1 h₂.1 hideal
        rfl
  let S_fix : Finset (HeightOneSpectrum E.CoordinateRing) := Finset.univ.image embedPt
  have hval_S_fix : ∀ v : HeightOneSpectrum E.CoordinateRing,
      (valFin E v).pole xMinus = if v ∈ S_fix then 2 else 0 := by
    intro v
    have _ : v.asIdeal.IsPrime := v.isPrime
    obtain ⟨x₀, y₀, hns, hv⟩ := prime_ideal_eq_XYIdeal E v.asIdeal v.ne_bot
    rw [valFin_pole_xMinus E hq_ge hsub_q hEq_frob_Ω v hns hv]
    have hiff : (x₀ ^ q = x₀ ∧ y₀ ^ q = y₀) ↔ v ∈ S_fix := by
      constructor
      · rintro ⟨hx0, hy0⟩
        have hfix : (frobPtHom W)^[k] (Affine.Point.some x₀ y₀ hns) = Affine.Point.some x₀ y₀ hns := by
          obtain ⟨h', hh'⟩ := frob_iter_some W k hns
          rw [hh']
          congr 1
        refine Finset.mem_image.mpr ⟨⟨⟨Affine.Point.some x₀ y₀ hns, hfix⟩, Affine.Point.some_ne_zero hns⟩,
          Finset.mem_univ _, ?_⟩
        ext : 1
        exact hv.symm
      · intro hmem
        obtain ⟨⟨⟨P', hP'⟩, hne'⟩, _, hv_eq⟩ := Finset.mem_image.mp hmem
        cases P' with
        | zero => exact absurd rfl hne'
        | some x y h =>
          have hideal : CoordinateRing.XYIdeal E x (C y) = CoordinateRing.XYIdeal E x₀ (C y₀) := by
            rw [← hv]; exact congrArg HeightOneSpectrum.asIdeal hv_eq
          obtain ⟨rfl, rfl⟩ := XYIdeal_injective E h.1 hns.1 hideal
          obtain ⟨h', hh'⟩ := frob_iter_some W k h
          have heq : Affine.Point.some (x ^ q) (y ^ q) h' = Affine.Point.some x y h :=
            hh'.symm.trans hP'
          injection heq with hx hy
          exact ⟨hx, hy⟩
    by_cases h : x₀ ^ q = x₀ ∧ y₀ ^ q = y₀
    · rw [if_pos h, if_pos (hiff.mp h)]
    · rw [if_neg h, if_neg (mt hiff.mpr h)]
  have hsum_fin : (∑ᶠ v : HeightOneSpectrum E.CoordinateRing, (valFin E v).pole xMinus) =
      2 * (S_fix.card : ℤ) := by
    rw [finsum_eq_sum_of_support_subset _ (s := S_fix) (fun v hv ↦ by
      simp only [Function.mem_support, ne_eq, hval_S_fix v] at hv
      by_contra hnot
      have hnot' : v ∉ S_fix := hnot
      rw [if_neg hnot'] at hv
      exact hv rfl)]
    rw [Finset.sum_congr rfl fun v hv ↦ by rw [hval_S_fix v, if_pos hv]]
    simp only [Finset.sum_const]
    ring
  have hcard_pts : S_fix.card + 1 = Nat.card {P₀ : E.Point // (frobPtHom W)^[k] P₀ = P₀} := by
    have h1 : S_fix.card = Fintype.card FixNe0 := by
      rw [Finset.card_image_of_injective _ hembed_inj, Finset.card_univ]
    have eOpt : {P₀ : E.Point // (frobPtHom W)^[k] P₀ = P₀} ≃ Option FixNe0 :=
      { toFun := fun P₀ ↦ if h : P₀.1 = 0 then none else some ⟨P₀, h⟩
        invFun := fun o ↦ match o with
          | none => ⟨0, frob_iter_zero W k⟩
          | some P₀ => P₀.1
        left_inv := fun P₀ ↦ by
          by_cases h : P₀.1 = 0
          · simp [h]; exact Subtype.ext h.symm
          · simp [h]
        right_inv := fun o ↦ by
          cases o with
          | none => simp
          | some P₀ => simp [P₀.2] }
    rw [h1, Nat.card_eq_fintype_card, Fintype.card_congr eOpt, Fintype.card_option]
  have hcoe := ptH_coe E (Qk - P)
  rw [hQP_htInt] at hcoe
  unfold poleDeg at hcoe
  rw [hsum_fin, hinf_xMinus] at hcoe
  have hcard_z : (S_fix.card : ℤ) + 1 = (Nat.card {P₀ : E.Point // (frobPtHom W)^[k] P₀ = P₀} : ℤ) := by
    exact_mod_cast hcard_pts
  have h2 : (ptH E (Qk - P) : ℤ) = 2 * (Nat.card {P₀ : E.Point // (frobPtHom W)^[k] P₀ = P₀} : ℤ) := by
    omega
  exact_mod_cast h2

/-- `poleDeg E (u ^ m) = m * poleDeg E u` for any `m ≥ 1`. -/
lemma poleDeg_pow {Ω : Type*} [Field Ω] [IsAlgClosed Ω]
    (E : WeierstrassCurve.Affine Ω) [E.IsElliptic] (u : E.FunctionField) (m : ℕ) (hm : 1 ≤ m) :
    poleDeg E (u ^ m) = (m : ℤ) * poleDeg E u := by
  by_cases hu : u = 0
  · subst hu; rw [zero_pow (by omega)]; simp [poleDeg, ValOrd.pole_zero]
  · have hum : u ^ m ≠ 0 := pow_ne_zero m hu
    have hpole_val : ∀ (v : ValOrd Ω E.FunctionField), v.pole (u ^ m) = (m : ℤ) * v.pole u := by
      intro v
      unfold ValOrd.pole
      rw [if_neg hum, if_neg hu, v.ord_pow hu m]
      by_cases h : 0 ≤ -v.ord u
      · have hm0 : (0 : ℤ) ≤ (m : ℤ) := Nat.cast_nonneg m
        have hmul : 0 ≤ -(↑m * v.ord u) := by
          have : -(↑m * v.ord u) = (m : ℤ) * (-v.ord u) := by ring
          rw [this]; exact mul_nonneg hm0 h
        rw [max_eq_right h, max_eq_right hmul]; ring
      · have hlt : -v.ord u < 0 := not_le.mp h
        have hmul : -(↑m * v.ord u) ≤ 0 := by
          have hm0 : (0 : ℤ) ≤ (m : ℤ) := Nat.cast_nonneg m
          have : -(↑m * v.ord u) = (m : ℤ) * (-v.ord u) := by ring
          rw [this]; exact mul_nonpos_of_nonneg_of_nonpos hm0 hlt.le
        rw [max_eq_left hlt.le, max_eq_left hmul, mul_zero]
    unfold poleDeg
    have hfun : (fun v : HeightOneSpectrum E.CoordinateRing ↦ (valFin E v).pole (u ^ m)) =
        (fun v ↦ (m : ℤ) * (valFin E v).pole u) := funext fun v ↦ hpole_val (valFin E v)
    rw [hfun, hpole_val (valInf E)]
    let S := (pole_fin_support_finite E u).toFinset
    rw [finsum_eq_sum_of_support_subset _ (s := S) (fun v hv ↦ by
      simp only [Function.mem_support, ne_eq] at hv
      have : (valFin E v).pole u ≠ 0 := fun h0 ↦ hv (by rw [h0, mul_zero])
      exact (pole_fin_support_finite E u).mem_toFinset.mpr this)]
    rw [finsum_eq_sum_of_support_subset (fun v ↦ (valFin E v).pole u) (s := S) (fun v hv ↦
      (pole_fin_support_finite E u).mem_toFinset.mpr hv)]
    rw [← Finset.mul_sum]; ring

/-- `ptH E (R - Q) = p * ptH E (Q - P)` for Frobenius points `P, Q, R`. -/
lemma ptH_frob_R_sub_Q (W : WeierstrassCurve (ZMod p)) [W.IsElliptic] :
    let Ω := AlgebraicClosure (ZMod p)
    let E : WeierstrassCurve.Affine Ω := W.toAffine.baseChange Ω
    have _ : E.IsElliptic := baseChange_isElliptic_algClosure W
    let P : (E.baseChange E.FunctionField).Point :=
      Affine.Point.some (xK E) (yK E) (generic_nonsingular_K E)
    let Q : (E.baseChange E.FunctionField).Point :=
      Affine.Point.some (xK E ^ (p ^ 1)) (yK E ^ (p ^ 1)) (generic_frob_eq W 1).2
    let R : (E.baseChange E.FunctionField).Point :=
      Affine.Point.some (xK E ^ (p ^ 2)) (yK E ^ (p ^ 2)) (generic_frob_eq W 2).2
    ptH E (R - Q) = p * ptH E (Q - P) := by
  have hp : p.Prime := hpFact.out
  let Ω := AlgebraicClosure (ZMod p)
  let E : WeierstrassCurve.Affine Ω := W.toAffine.baseChange Ω
  have _ : E.IsElliptic := baseChange_isElliptic_algClosure W
  have _ : CharP Ω p := charP_of_injective_algebraMap (algebraMap (ZMod p) Ω).injective p
  have _ : CharP E.CoordinateRing p :=
    charP_of_injective_algebraMap (algebraMap Ω E.CoordinateRing).injective p
  have _ : CharP E.FunctionField p :=
    charP_of_injective_algebraMap (algebraMap Ω E.FunctionField).injective p
  let P : (E.baseChange E.FunctionField).Point :=
    Affine.Point.some (xK E) (yK E) (generic_nonsingular_K E)
  let Q : (E.baseChange E.FunctionField).Point :=
    Affine.Point.some (xK E ^ (p ^ 1)) (yK E ^ (p ^ 1)) (generic_frob_eq W 1).2
  let R : (E.baseChange E.FunctionField).Point :=
    Affine.Point.some (xK E ^ (p ^ 2)) (yK E ^ (p ^ 2)) (generic_frob_eq W 2).2
  have hQ_eq : Q = Affine.Point.some (xK E ^ p) (yK E ^ p) (by simpa [pow_one] using (generic_frob_eq W 1).2) := by
    dsimp only [Q]; congr 1 <;> rw [pow_one]
  change ptH E (R - Q) = p * ptH E (Q - P)
  rw [hQ_eq]
  set Q1 : (E.baseChange E.FunctionField).Point :=
    Affine.Point.some (xK E ^ p) (yK E ^ p) (by simpa [pow_one] using (generic_frob_eq W 1).2)
  have hxp_ne : xK E ^ p ≠ xK E := by
    intro heq
    have h1 := congrArg (ordInf E) heq
    rw [ordInf_pow E (xK_ne_zero E) p, ordInf_xK E] at h1
    have := hp.two_le; omega
  have hxp2_ne : xK E ^ (p ^ 2) ≠ xK E ^ p := by
    intro heq
    have h1 := congrArg (ordInf E) heq
    rw [ordInf_pow E (xK_ne_zero E) (p ^ 2), ordInf_pow E (xK_ne_zero E) p, ordInf_xK E] at h1
    have hlt : p < p ^ 2 := by nlinarith [hp.two_le]
    omega
  let Wk := E.baseChange E.FunctionField
  set xRQ := Wk.addX (xK E ^ (p ^ 2)) (xK E ^ p)
      (Wk.slope (xK E ^ (p ^ 2)) (xK E ^ p) (yK E ^ (p ^ 2)) (Wk.negY (xK E ^ p) (yK E ^ p)))
  set xQP := Wk.addX (xK E ^ p) (xK E)
      (Wk.slope (xK E ^ p) (xK E) (yK E ^ p) (Wk.negY (xK E) (yK E)))
  have hxRQ_eq : xRQ = xQP ^ p := by
    have hK_a : ∀ c : ZMod p,
        (algebraMap Ω E.FunctionField (algebraMap (ZMod p) Ω c)) ^ p =
          algebraMap Ω E.FunctionField (algebraMap (ZMod p) Ω c) := fun c ↦ by
      rw [← map_pow, ← map_pow, ZMod.pow_card]
    have ha1 : Wk.a₁ ^ p = Wk.a₁ := hK_a W.a₁
    have ha2 : Wk.a₂ ^ p = Wk.a₂ := hK_a W.a₂
    have ha3 : Wk.a₃ ^ p = Wk.a₃ := hK_a W.a₃
    have hpow2x : xK E ^ (p ^ 2) = (xK E ^ p) ^ p := by rw [sq, pow_mul]
    have hpow2y : yK E ^ (p ^ 2) = (yK E ^ p) ^ p := by rw [sq, pow_mul]
    have hfrob_sub : ∀ u w : E.FunctionField, (u - w) ^ p = u ^ p - w ^ p := fun u w ↦ by
      simpa using sub_pow_prime_pow 1 u w
    have hfrob_add : ∀ u w : E.FunctionField, (u + w) ^ p = u ^ p + w ^ p := fun u w ↦
      add_pow_char u w p
    have hfrob_neg : ∀ u : E.FunctionField, (-u) ^ p = -(u ^ p) := fun u ↦ by
      have := hfrob_sub 0 u
      simpa [zero_pow hp.ne_zero] using this
    have hnegY : Wk.negY (xK E ^ p) (yK E ^ p) = (Wk.negY (xK E) (yK E)) ^ p := by
      unfold Affine.negY
      rw [hfrob_sub, hfrob_sub, hfrob_neg, mul_pow, ha1, ha3]
    have hsl : Wk.slope (xK E ^ (p ^ 2)) (xK E ^ p) (yK E ^ (p ^ 2)) (Wk.negY (xK E ^ p) (yK E ^ p)) =
        (Wk.slope (xK E ^ p) (xK E) (yK E ^ p) (Wk.negY (xK E) (yK E))) ^ p := by
      rw [Affine.slope_of_X_ne hxp2_ne, Affine.slope_of_X_ne hxp_ne, div_pow, hfrob_sub, hfrob_sub,
        hpow2x, hpow2y, hnegY]
    dsimp only [xRQ, xQP]
    unfold Affine.addX
    rw [hsl, hpow2x, hfrob_sub, hfrob_sub, hfrob_sub, hfrob_add, mul_pow, ha1, ha2,
      ← pow_mul, mul_comm p 2, pow_mul]
  have h1 : ptHInt E (R - Q1) = poleDeg E xRQ := by
    change ptHInt E (R + -Q1) = poleDeg E xRQ
    dsimp only [R, Q1]
    rw [Affine.Point.neg_some, Affine.Point.add_of_X_ne hxp2_ne]
    rfl
  have h2 : ptHInt E (Q1 - P) = poleDeg E xQP := by
    change ptHInt E (Q1 + -P) = poleDeg E xQP
    dsimp only [Q1, P]
    rw [Affine.Point.neg_some, Affine.Point.add_of_X_ne hxp_ne]
    rfl
  have hcoe1 := ptH_coe E (R - Q1)
  have hcoe2 := ptH_coe E (Q1 - P)
  rw [h1, hxRQ_eq, poleDeg_pow E xQP p hp.one_le, ← h2, ← hcoe2] at hcoe1
  exact_mod_cast hcoe1

end FrobHeight

section CardEp2

variable {p : ℕ} [hpFact : Fact p.Prime]

private lemma exists_nonSquare_zmod (hp2 : p ≠ 2) :
    ∃ u : ZMod p, u ≠ 0 ∧ ∀ t : ZMod p, t ^ 2 ≠ u := by
  have hp : p.Prime := hpFact.out
  let sq : (ZMod p)ˣ →* (ZMod p)ˣ :=
    { toFun := fun x ↦ x ^ 2
      map_one' := one_pow 2
      map_mul' := fun x y ↦ mul_pow x y 2 }
  have hnot_inj : ¬ Function.Injective sq := by
    intro hinj
    have hneg1 : sq (-1) = sq 1 := by simp [sq]
    have heq : (-1 : (ZMod p)ˣ) = 1 := hinj hneg1
    have h2 : (2 : ZMod p) = 0 := by
      have h1 : (-1 : ZMod p) = 1 := congrArg Units.val heq
      linear_combination -h1
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h2
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hdvd)
  have hnot_surj : ¬ Function.Surjective sq := fun hsurj ↦
    hnot_inj ((Finite.injective_iff_surjective (f := sq)).mpr hsurj)
  have hex : ∃ u : (ZMod p)ˣ, ∀ t : (ZMod p)ˣ, t ^ 2 ≠ u := by
    by_contra hall
    apply hnot_surj
    intro u
    by_contra hnone
    apply hall
    exact ⟨u, fun t ht ↦ hnone ⟨t, ht⟩⟩
  obtain ⟨u, hu⟩ := hex
  refine ⟨u.1, u.ne_zero, fun t ht ↦ ?_⟩
  have ht0 : t ≠ 0 := fun h0 ↦ u.ne_zero (by rw [← ht, h0]; norm_num)
  exact hu (Units.mk0 t ht0) (Units.ext (by simpa using ht))

private lemma card_sq_plus_twist (hp2 : p ≠ 2) {u : ZMod p} (hu0 : u ≠ 0)
    (hu_nsq : ∀ t : ZMod p, t ^ 2 ≠ u) (c : ZMod p) :
    Fintype.card {y : ZMod p // y ^ 2 = c} + Fintype.card {y : ZMod p // u * y ^ 2 = c} = 2 := by
  have hp : p.Prime := hpFact.out
  have h2ne : (2 : ZMod p) ≠ 0 := fun h0 ↦
    hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 p).mp h0))
  have hcard_sq : ∀ {r : ZMod p}, r ≠ 0 → Fintype.card {y : ZMod p // y ^ 2 = r ^ 2} = 2 := by
    intro r hr
    have hne : r ≠ -r := fun h ↦ h2ne (by
      have : (2 : ZMod p) * r = 0 := by linear_combination h
      exact (mul_eq_zero.mp this).resolve_right hr)
    let e : {y : ZMod p // y ^ 2 = r ^ 2} ≃ Bool :=
      { toFun := fun y ↦ decide (y.1 = r)
        invFun := fun b ↦ if b then ⟨r, rfl⟩ else ⟨-r, by ring⟩
        left_inv := fun ⟨y, hy⟩ ↦ by
          have hfac : (y - r) * (y + r) = 0 := by linear_combination hy
          rcases mul_eq_zero.mp hfac with h1 | h2
          · have hyr : y = r := sub_eq_zero.mp h1
            subst hyr; simp
          · have hyr : y = -r := eq_neg_of_add_eq_zero_left h2
            subst hyr; simp [hne.symm]
        right_inv := fun b ↦ by cases b <;> simp [hne.symm] }
    rw [Fintype.card_congr e]; rfl
  by_cases hc0 : c = 0
  · subst hc0
    have h1 : Fintype.card {y : ZMod p // y ^ 2 = 0} = 1 := by
      have _ : Unique {y : ZMod p // y ^ 2 = 0} :=
        { default := ⟨0, by simp⟩
          uniq := fun ⟨y, hy⟩ ↦ Subtype.ext (eq_zero_of_pow_eq_zero hy) }
      exact Fintype.card_unique
    have h2 : Fintype.card {y : ZMod p // u * y ^ 2 = 0} = 1 := by
      have _ : Unique {y : ZMod p // u * y ^ 2 = 0} :=
        { default := ⟨0, by simp⟩
          uniq := fun ⟨y, hy⟩ ↦ Subtype.ext (eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hy).resolve_left hu0)) }
      exact Fintype.card_unique
    omega
  · by_cases hcsq : ∃ r : ZMod p, r ^ 2 = c
    · obtain ⟨r, rfl⟩ := hcsq
      have hr0 : r ≠ 0 := fun h0 ↦ hc0 (by rw [h0]; norm_num)
      have h1 : Fintype.card {y : ZMod p // y ^ 2 = r ^ 2} = 2 := hcard_sq hr0
      have h2 : Fintype.card {y : ZMod p // u * y ^ 2 = r ^ 2} = 0 := by
        rw [Fintype.card_eq_zero_iff]
        refine ⟨fun ⟨y, hy⟩ ↦ ?_⟩
        have hy0 : y ≠ 0 := fun h0 ↦ hc0 (by rw [← hy, h0]; ring)
        exact hu_nsq (r / y) (by field_simp [hy0]; linear_combination -hy)
      omega
    · have h1 : Fintype.card {y : ZMod p // y ^ 2 = c} = 0 := by
        rw [Fintype.card_eq_zero_iff]
        exact ⟨fun ⟨y, hy⟩ ↦ hcsq ⟨y, hy⟩⟩
      -- Since `u` and `c` are both non-squares in `(ZMod p)ˣ`, `c / u` is a square!
      have hcu_sq : ∃ r : ZMod p, r ^ 2 = c / u := by
        let sq : (ZMod p)ˣ →* (ZMod p)ˣ :=
          { toFun := fun x ↦ x ^ 2
            map_one' := one_pow 2
            map_mul' := fun x y ↦ mul_pow x y 2 }
        let S : Finset (ZMod p)ˣ := Finset.univ.image sq
        have hker : Fintype.card sq.ker = 2 := by
          have hne : (1 : (ZMod p)ˣ) ≠ -1 := fun h ↦ h2ne (by
            have h1 : (1 : ZMod p) = -1 := congrArg Units.val h
            linear_combination h1)
          let e : sq.ker ≃ Bool :=
            { toFun := fun x ↦ decide (x.1 = 1)
              invFun := fun b ↦ if b then ⟨1, by simp [sq]⟩ else ⟨-1, by simp [sq]⟩
              left_inv := fun ⟨x, hx⟩ ↦ by
                have hx2 : (x.1 - 1) * (x.1 + 1) = 0 := by
                  have h1 : x.1 ^ 2 = 1 := congrArg Units.val hx
                  linear_combination h1
                rcases mul_eq_zero.mp hx2 with h1 | h2
                · have hx1 : x = 1 := Units.ext (sub_eq_zero.mp h1)
                  subst hx1; simp
                · have hx1 : x = -1 := Units.ext (eq_neg_of_add_eq_zero_left h2)
                  subst hx1; simp [hne.symm]
              right_inv := fun b ↦ by cases b <;> simp [hne.symm] }
          rw [Fintype.card_congr e]; rfl
        have hS_card : 2 * S.card = Fintype.card (ZMod p)ˣ := by
          have h1 : S.card = Fintype.card sq.range := by
            rw [← Fintype.card_coe]
            refine Fintype.card_congr
              { toFun := fun x ↦ ⟨x.1, by obtain ⟨a, _, ha⟩ := Finset.mem_image.mp x.2; exact ⟨a, ha⟩⟩
                invFun := fun x ↦ ⟨x.1, by obtain ⟨a, ha⟩ := x.2; exact Finset.mem_image.mpr ⟨a, Finset.mem_univ _, ha⟩⟩
                left_inv := fun _ ↦ rfl
                right_inv := fun _ ↦ rfl }
          have h2 := Subgroup.card_eq_card_quotient_mul_card_subgroup sq.ker
          have h3 : Fintype.card ((ZMod p)ˣ ⧸ sq.ker) = Fintype.card sq.range :=
            Fintype.card_congr (QuotientGroup.quotientKerEquivRange sq).toEquiv
          rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
            h3, hker] at h2
          omega
        let uU : (ZMod p)ˣ := Units.mk0 u hu0
        let cU : (ZMod p)ˣ := Units.mk0 c hc0
        have huU_not : uU ∉ S := by
          intro hmem
          obtain ⟨t, _, ht⟩ := Finset.mem_image.mp hmem
          exact hu_nsq t.1 (congrArg Units.val ht)
        have hcU_not : cU ∉ S := by
          intro hmem
          obtain ⟨t, _, ht⟩ := Finset.mem_image.mp hmem
          exact hcsq ⟨t.1, congrArg Units.val ht⟩
        let uS : Finset (ZMod p)ˣ := S.image (uU * ·)
        have hdisj : Disjoint S uS := by
          rw [Finset.disjoint_left]
          intro x hx hxu
          obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hxu
          obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hx
          obtain ⟨b, _, hb⟩ := Finset.mem_image.mp hy
          apply huU_not
          refine Finset.mem_image.mpr ⟨a * b⁻¹, Finset.mem_univ _, ?_⟩
          change (a * b⁻¹) ^ 2 = uU
          rw [mul_pow, inv_pow]
          have ha' : a ^ 2 = uU * y := ha
          have hb' : b ^ 2 = y := hb
          rw [ha', hb', mul_inv_cancel_right]
        have huS_card : uS.card = S.card :=
          Finset.card_image_of_injective S (mul_right_injective uU)
        have hunion : S ∪ uS = Finset.univ := by
          apply Finset.eq_univ_of_card
          rw [Finset.card_union_of_disjoint hdisj, huS_card]
          omega
        have hcU_in : cU ∈ uS := by
          have : cU ∈ S ∪ uS := by rw [hunion]; exact Finset.mem_univ cU
          exact (Finset.mem_union.mp this).resolve_left hcU_not
        obtain ⟨y, hy, hyc⟩ := Finset.mem_image.mp hcU_in
        obtain ⟨r, _, hr⟩ := Finset.mem_image.mp hy
        refine ⟨r.1, ?_⟩
        have h1 : u * r.1 ^ 2 = c := by
          have := congrArg Units.val hyc
          have hr' : r.1 ^ 2 = y.1 := congrArg Units.val hr
          simpa [uU, cU, hr'] using this
        field_simp [hu0]
        linear_combination h1
      obtain ⟨r, hr⟩ := hcu_sq
      have hr0 : r ≠ 0 := fun h0 ↦ hc0 (by
        have h1 : c / u = 0 := by rw [← hr, h0]; norm_num
        exact (div_eq_zero_iff.mp h1).resolve_right hu0)
      have heq_sub : {y : ZMod p // u * y ^ 2 = c} ≃ {y : ZMod p // y ^ 2 = r ^ 2} :=
        { toFun := fun ⟨y, hy⟩ ↦ ⟨y, by rw [hr]; field_simp [hu0]; linear_combination hy⟩
          invFun := fun ⟨y, hy⟩ ↦ ⟨y, by rw [hr] at hy; field_simp [hu0] at hy; linear_combination hy⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      rw [h1, Fintype.card_congr heq_sub, hcard_sq hr0]

private lemma card_fix1_eq (W : WeierstrassCurve (ZMod p)) [W.IsElliptic] :
    Nat.card {P₀ : (W.toAffine.baseChange (AlgebraicClosure (ZMod p))).Point //
      frobPtHom W P₀ = P₀} = Nat.card W.toAffine.Point := by
  let Ω := AlgebraicClosure (ZMod p)
  let E : WeierstrassCurve.Affine Ω := W.toAffine.baseChange Ω
  have _ : E.IsElliptic := baseChange_isElliptic_algClosure W
  let fwd : W.toAffine.Point → {P₀ : E.Point // frobPtHom W P₀ = P₀} := fun P ↦
    match P with
    | .zero => ⟨0, map_zero _⟩
    | .some x y h =>
      have hnsΩ : E.Nonsingular (algebraMap (ZMod p) Ω x) (algebraMap (ZMod p) Ω y) :=
        ((W.toAffine).baseChange_nonsingular (Algebra.ofId (ZMod p) Ω).injective x y).mpr h
      ⟨Affine.Point.some (algebraMap (ZMod p) Ω x) (algebraMap (ZMod p) Ω y) hnsΩ, by
        rw [frobPtHom_some]
        have hx : (algebraMap (ZMod p) Ω x) ^ p = algebraMap (ZMod p) Ω x := by
          rw [← map_pow, ZMod.pow_card]
        have hy : (algebraMap (ZMod p) Ω y) ^ p = algebraMap (ZMod p) Ω y := by
          rw [← map_pow, ZMod.pow_card]
        congr 1⟩
  have hfwd_inj : Function.Injective fwd := by
    intro P₁ P₂ h
    cases P₁ with
    | zero =>
      cases P₂ with
      | zero => rfl
      | some x₂ y₂ h₂ =>
        have := congrArg Subtype.val h
        change Affine.Point.zero = Affine.Point.some _ _ _ at this
        cases this
    | some x₁ y₁ h₁ =>
      cases P₂ with
      | zero =>
        have := congrArg Subtype.val h
        change Affine.Point.some _ _ _ = Affine.Point.zero at this
        cases this
      | some x₂ y₂ h₂ =>
        have := congrArg Subtype.val h
        change Affine.Point.some _ _ _ = Affine.Point.some _ _ _ at this
        injection this with hx hy
        have hx' := (algebraMap (ZMod p) Ω).injective hx
        have hy' := (algebraMap (ZMod p) Ω).injective hy
        subst hx'; subst hy'; rfl
  have hfwd_surj : Function.Surjective fwd := by
    rintro ⟨P₀, hP₀⟩
    cases P₀ with
    | zero => exact ⟨0, Subtype.ext rfl⟩
    | some x₀ y₀ h₀ =>
      rw [frobPtHom_some] at hP₀
      injection hP₀ with hx₀ hy₀
      have hcard : Fintype.card (ZMod p) = p := ZMod.card p
      obtain ⟨x, rfl⟩ := (mem_range_iff_pow_card_eq (ZMod p) x₀).mp (by rwa [hcard])
      obtain ⟨y, rfl⟩ := (mem_range_iff_pow_card_eq (ZMod p) y₀).mp (by rwa [hcard])
      have hnsF : W.toAffine.Nonsingular x y :=
        ((W.toAffine).baseChange_nonsingular (Algebra.ofId (ZMod p) Ω).injective x y).mp h₀
      exact ⟨Affine.Point.some x y hnsF, Subtype.ext rfl⟩
  exact (Nat.card_congr (Equiv.ofBijective fwd ⟨hfwd_inj, hfwd_surj⟩)).symm

private lemma ordInf_xPlus_eq (hp2 : p ≠ 2) (W : WeierstrassCurve (ZMod p)) [W.IsElliptic]
    (ha₁ : W.a₁ = 0) (ha₂ : W.a₂ = 0) (ha₃ : W.a₃ = 0) :
    let Ω := AlgebraicClosure (ZMod p)
    let E : WeierstrassCurve.Affine Ω := W.toAffine.baseChange Ω
    have _ : E.IsElliptic := baseChange_isElliptic_algClosure W
    ordInf E (((yK E ^ p - yK E) / (xK E ^ p - xK E)) ^ 2 - xK E ^ p - xK E) = -2 := by
  have hp : p.Prime := hpFact.out
  let Ω := AlgebraicClosure (ZMod p)
  let E : WeierstrassCurve.Affine Ω := W.toAffine.baseChange Ω
  have _ : E.IsElliptic := baseChange_isElliptic_algClosure W
  have hEa₁ : E.a₁ = 0 := by change algebraMap (ZMod p) Ω W.a₁ = 0; rw [ha₁, map_zero]
  have hEa₂ : E.a₂ = 0 := by change algebraMap (ZMod p) Ω W.a₂ = 0; rw [ha₂, map_zero]
  have hEa₃ : E.a₃ = 0 := by change algebraMap (ZMod p) Ω W.a₃ = 0; rw [ha₃, map_zero]
  let Wk := E.baseChange E.FunctionField
  have hWka₁ : Wk.a₁ = 0 := by change algebraMap Ω E.FunctionField E.a₁ = 0; rw [hEa₁, map_zero]
  have hWka₂ : Wk.a₂ = 0 := by change algebraMap Ω E.FunctionField E.a₂ = 0; rw [hEa₂, map_zero]
  have hWka₃ : Wk.a₃ = 0 := by change algebraMap Ω E.FunctionField E.a₃ = 0; rw [hEa₃, map_zero]
  have hxp_ne : xK E ^ p ≠ xK E := by
    intro heq
    have h1 := congrArg (ordInf E) heq
    rw [ordInf_pow E (xK_ne_zero E) p, ordInf_xK E] at h1
    have := hp.two_le; omega
  have hne_DK : xK E ^ p - xK E ≠ 0 := sub_ne_zero.mpr hxp_ne
  set xPlus : E.FunctionField :=
    ((yK E ^ p - yK E) / (xK E ^ p - xK E)) ^ 2 - xK E ^ p - xK E
  set v := valInf E
  have hox : v.ord (xK E) = -2 := ordInf_xK E
  have hoy : v.ord (yK E) = -3 := ordInf_yK E
  have hoxp : v.ord (xK E ^ p) = -2 * (p : ℤ) := by rw [v.ord_pow (xK_ne_zero E) p, hox]; ring
  have hoyp : v.ord (yK E ^ p) = -3 * (p : ℤ) := by rw [v.ord_pow (yK_ne_zero E) p, hoy]; ring
  have hden_ord : v.ord ((xK E ^ p - xK E) ^ 2) = -4 * (p : ℤ) := by
    have hsub := v.ord_sub_eq_left (pow_ne_zero p (xK_ne_zero E)) (xK_ne_zero E)
      (by have := hp.two_le; omega)
    rw [v.ord_pow hne_DK 2, hsub.2, hoxp]; norm_num; ring
  have hEq_P : yK E ^ 2 = xK E ^ 3 + Wk.a₄ * xK E + Wk.a₆ := by
    have h := (Affine.equation_iff (xK E) (yK E)).mp (generic_equation_K E)
    change yK E ^ 2 + Wk.a₁ * xK E * yK E + Wk.a₃ * yK E =
      xK E ^ 3 + Wk.a₂ * xK E ^ 2 + Wk.a₄ * xK E + Wk.a₆ at h
    rw [hWka₁, hWka₂, hWka₃] at h; simpa only [zero_mul, add_zero] using h
  have hEq_Q : (yK E ^ p) ^ 2 = (xK E ^ p) ^ 3 + Wk.a₄ * xK E ^ p + Wk.a₆ := by
    have h := (Affine.equation_iff (xK E ^ p) (yK E ^ p)).mp (by simpa [pow_one] using (generic_frob_eq W 1).1)
    change (yK E ^ p) ^ 2 + Wk.a₁ * (xK E ^ p) * (yK E ^ p) + Wk.a₃ * (yK E ^ p) =
      (xK E ^ p) ^ 3 + Wk.a₂ * (xK E ^ p) ^ 2 + Wk.a₄ * (xK E ^ p) + Wk.a₆ at h
    rw [hWka₁, hWka₂, hWka₃] at h; simpa only [zero_mul, add_zero] using h
  have hnum_eq : (xK E ^ p - xK E) ^ 2 * xPlus =
      (xK E ^ p) ^ 2 * xK E +
      (-2 * yK E ^ p * yK E + Wk.a₄ * (xK E ^ p + xK E) + 2 * Wk.a₆ + xK E ^ p * xK E ^ 2) := by
    dsimp only [xPlus]
    have h1 : (xK E ^ p - xK E) ^ 2 * (((yK E ^ p - yK E) / (xK E ^ p - xK E)) ^ 2 - xK E ^ p - xK E) =
        (yK E ^ p - yK E) ^ 2 - (xK E ^ p + xK E) * (xK E ^ p - xK E) ^ 2 := by
      field_simp [hne_DK]; ring
    rw [h1]
    linear_combination hEq_Q + hEq_P
  have hlead_ne : (xK E ^ p) ^ 2 * xK E ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 (pow_ne_zero p (xK_ne_zero E))) (xK_ne_zero E)
  have hlead_ord : v.ord ((xK E ^ p) ^ 2 * xK E) = -4 * (p : ℤ) - 2 := by
    rw [v.ord_mul (pow_ne_zero 2 (pow_ne_zero p (xK_ne_zero E))) (xK_ne_zero E),
      v.ord_pow (pow_ne_zero p (xK_ne_zero E)) 2, hoxp, hox]
    norm_num; ring
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  set M : ℤ := -4 * (p : ℤ) - 1
  have hlx : v.leOrd (-2) (xK E) := Or.inr (by omega)
  have hly : v.leOrd (-3) (yK E) := Or.inr (by omega)
  have hlxp : v.leOrd (-2 * (p : ℤ)) (xK E ^ p) := Or.inr (by omega)
  have hlyp : v.leOrd (-3 * (p : ℤ)) (yK E ^ p) := Or.inr (by omega)
  have hsumx : v.leOrd (-2 * (p : ℤ)) (xK E ^ p + xK E) :=
    v.leOrd_add hlxp (v.leOrd_of_le (by omega) hlx)
  have ht1 : v.leOrd M (-2 * yK E ^ p * yK E) := by
    have : -2 * yK E ^ p * yK E = -(2 * yK E ^ p * yK E) := by ring
    rw [this]
    exact v.leOrd_neg (v.leOrd_of_le (by omega)
      (v.leOrd_mul (v.leOrd_mul (v.leOrd_natCast 2) hlyp) hly))
  have ht2 : v.leOrd M (Wk.a₄ * (xK E ^ p + xK E)) :=
    v.leOrd_of_le (by omega) (v.leOrd_mul (v.leOrd_base E.a₄) hsumx)
  have ht3 : v.leOrd M (2 * Wk.a₆) :=
    v.leOrd_of_le (by omega) (v.leOrd_mul (v.leOrd_natCast 2) (v.leOrd_base E.a₆))
  have ht4 : v.leOrd M (xK E ^ p * xK E ^ 2) :=
    v.leOrd_of_le (by simp only [Nat.cast_ofNat]; omega) (v.leOrd_mul hlxp (v.leOrd_pow hlx 2))
  have htail := v.leOrd_add (v.leOrd_add (v.leOrd_add ht1 ht2) ht3) ht4
  have hnum_ord := v.ord_add_eq_of_leOrd hlead_ne (v.leOrd_of_le (by omega) htail)
  rw [← hnum_eq] at hnum_ord
  have hxP_ne : xPlus ≠ 0 := right_ne_zero_of_mul hnum_ord.1
  have hmul_ord := v.ord_mul (pow_ne_zero 2 hne_DK) hxP_ne
  rw [hnum_ord.2, hden_ord, hlead_ord] at hmul_ord
  change v.ord xPlus = -2; omega

set_option maxHeartbeats 400000 in
/-- Surjectivity of `1 + π : E(Ω) → E(Ω)` for short Weierstrass `W` over `ZMod p` (`p ≠ 2`),
    proved via `product_formula` on `x(Q + P) - x₀`. -/
private lemma frob_add_id_surj (hp2 : p ≠ 2) (W : WeierstrassCurve (ZMod p)) [W.IsElliptic]
    (ha₁ : W.a₁ = 0) (ha₂ : W.a₂ = 0) (ha₃ : W.a₃ = 0)
    (Q₀ : (W.toAffine.baseChange (AlgebraicClosure (ZMod p))).Point) :
    ∃ P₁ : (W.toAffine.baseChange (AlgebraicClosure (ZMod p))).Point,
      P₁ + frobPtHom W P₁ = Q₀ := by
  have hp : p.Prime := hpFact.out
  have h2ne_F : (2 : ZMod p) ≠ 0 := fun h0 ↦
    hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 p).mp h0))
  let Ω := AlgebraicClosure (ZMod p)
  let E : WeierstrassCurve.Affine Ω := W.toAffine.baseChange Ω
  have _ : E.IsElliptic := baseChange_isElliptic_algClosure W
  have _ : CharP Ω p := charP_of_injective_algebraMap (algebraMap (ZMod p) Ω).injective p
  have _ : CharP E.CoordinateRing p :=
    charP_of_injective_algebraMap (algebraMap Ω E.CoordinateRing).injective p
  have _ : CharP E.FunctionField p :=
    charP_of_injective_algebraMap (algebraMap Ω E.FunctionField).injective p
  have _ : IsDedekindDomain E.CoordinateRing := isDedekindDomain_coordinateRing E
  have h2ne_Ω : (2 : Ω) ≠ 0 := by
    intro h0; apply h2ne_F; apply (algebraMap (ZMod p) Ω).injective
    simpa [map_ofNat] using h0
  have hEa₁ : E.a₁ = 0 := by change algebraMap (ZMod p) Ω W.a₁ = 0; rw [ha₁, map_zero]
  have hEa₂ : E.a₂ = 0 := by change algebraMap (ZMod p) Ω W.a₂ = 0; rw [ha₂, map_zero]
  have hEa₃ : E.a₃ = 0 := by change algebraMap (ZMod p) Ω W.a₃ = 0; rw [ha₃, map_zero]
  have hE_eq_iff : ∀ x y : Ω, E.Equation x y ↔ y ^ 2 = x ^ 3 + E.a₄ * x + E.a₆ := fun x y ↦ by
    rw [Affine.equation_iff, hEa₁, hEa₂, hEa₃]; simp
  have hE_negY : ∀ x y : Ω, E.negY x y = -y := fun x y ↦ by
    unfold Affine.negY; rw [hEa₁, hEa₃]; simp
  cases Q₀ with
  | zero => exact ⟨0, by rw [map_zero, add_zero]; rfl⟩
  | some x₀ y₀ h₀ =>
    let Wk := E.baseChange E.FunctionField
    have hWka₁ : Wk.a₁ = 0 := by change algebraMap Ω E.FunctionField E.a₁ = 0; rw [hEa₁, map_zero]
    have hWka₂ : Wk.a₂ = 0 := by change algebraMap Ω E.FunctionField E.a₂ = 0; rw [hEa₂, map_zero]
    have hWka₃ : Wk.a₃ = 0 := by change algebraMap Ω E.FunctionField E.a₃ = 0; rw [hEa₃, map_zero]
    have hxp_ne : xK E ^ p ≠ xK E := by
      intro heq
      have h1 := congrArg (ordInf E) heq
      rw [ordInf_pow E (xK_ne_zero E) p, ordInf_xK E] at h1
      have := hp.two_le; omega
    have hne_DK : xK E ^ p - xK E ≠ 0 := sub_ne_zero.mpr hxp_ne
    set xPlus : E.FunctionField :=
      ((yK E ^ p - yK E) / (xK E ^ p - xK E)) ^ 2 - xK E ^ p - xK E
    set u : E.FunctionField := xPlus - algebraMap Ω E.FunctionField x₀
    have hordInf_xPlus : ordInf E xPlus = -2 := ordInf_xPlus_eq hp2 W ha₁ ha₂ ha₃
    have hxPlus_ne : xPlus ≠ 0 := by
      intro h0; rw [h0] at hordInf_xPlus; simp [ordInf] at hordInf_xPlus
    have hu_ordInf : u ≠ 0 ∧ ordInf E u = -2 := by
      have hle : (valInf E).ord xPlus + 1 ≤ 0 := by
        change ordInf E xPlus + 1 ≤ 0; omega
      have h := (valInf E).ord_add_eq_of_leOrd hxPlus_ne
        ((valInf E).leOrd_of_le hle
          ((valInf E).leOrd_neg ((valInf E).leOrd_base x₀)))
      have hu_eq : u = xPlus + -(algebraMap Ω E.FunctionField x₀) := sub_eq_add_neg _ _
      rw [← hu_eq] at h
      exact ⟨h.1, h.2.trans hordInf_xPlus⟩
    have hex_v : ∃ v : HeightOneSpectrum E.CoordinateRing, 0 < ordFin E v u := by
      by_contra hall
      have hle0 : ∀ v : HeightOneSpectrum E.CoordinateRing, ordFin E v u ≤ 0 :=
        fun v ↦ not_lt.mp fun hlt ↦ hall ⟨v, hlt⟩
      have hpf := product_formula E hu_ordInf.1
      rw [hu_ordInf.2] at hpf
      have hsum_le : (∑ᶠ v : HeightOneSpectrum E.CoordinateRing, ordFin E v u) ≤ 0 := by
        rw [finsum_eq_sum_of_support_subset _ (fun v hv ↦
          (ordFin_support_finite E hu_ordInf.1).mem_toFinset.mpr hv)]
        exact Finset.sum_nonpos fun v _ ↦ hle0 v
      omega
    obtain ⟨v, hv_pos⟩ := hex_v
    have _ : v.asIdeal.IsPrime := v.isPrime
    obtain ⟨x₁, y₁, h₁, hv_ideal⟩ := prime_ideal_eq_XYIdeal E v.asIdeal v.ne_bot
    have heval_zero_of_pos : ∀ f : E.CoordinateRing,
        0 < ordFin E v (algebraMap E.CoordinateRing E.FunctionField f) →
        evalPoint E h₁.1 f = 0 := by
      intro f hfpos
      by_cases hf0 : f = 0
      · rw [hf0, map_zero]
      · have hfK : algebraMap E.CoordinateRing E.FunctionField f ≠ 0 := map_ne_zero_K E hf0
        unfold ordFin at hfpos
        rw [if_neg hfK] at hfpos
        have hlog : (v.valuation E.FunctionField (algebraMap E.CoordinateRing E.FunctionField f)).log < 0 := by
          omega
        have hlt : v.valuation E.FunctionField (algebraMap E.CoordinateRing E.FunctionField f) < 1 := by
          have hvne : v.valuation E.FunctionField (algebraMap E.CoordinateRing E.FunctionField f) ≠ 0 :=
            (Valuation.ne_zero_iff _).mpr hfK
          rw [← WithZero.exp_log hvne]
          exact WithZero.exp_lt_exp.mpr hlog
        have hmem : f ∈ v.asIdeal := (HeightOneSpectrum.valuation_lt_one_iff_mem v f).mp hlt
        rw [hv_ideal, ← ker_evalPoint E h₁.1] at hmem
        exact hmem
    have hordFin_eq_zero_of_eval_ne : ∀ f : E.CoordinateRing,
        evalPoint E h₁.1 f ≠ 0 →
        ordFin E v (algebraMap E.CoordinateRing E.FunctionField f) = 0 := by
      intro f hfne
      have hf0 : f ≠ 0 := fun h0 ↦ hfne (by rw [h0, map_zero])
      have hfK : algebraMap E.CoordinateRing E.FunctionField f ≠ 0 := map_ne_zero_K E hf0
      have hnotmem : f ∉ v.asIdeal := by
        rw [hv_ideal, ← ker_evalPoint E h₁.1]; exact hfne
      have hval1 : v.valuation E.FunctionField (algebraMap E.CoordinateRing E.FunctionField f) = 1 := by
        rw [HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.intValuation_eq_one_iff]
        exact hnotmem
      unfold ordFin
      rw [if_neg hfK, hval1]; simp
    have hordFin_pos_of_eval_eq : ∀ f : E.CoordinateRing, f ≠ 0 →
        evalPoint E h₁.1 f = 0 →
        1 ≤ ordFin E v (algebraMap E.CoordinateRing E.FunctionField f) := by
      intro f hf0 hfeq
      have hfK : algebraMap E.CoordinateRing E.FunctionField f ≠ 0 := map_ne_zero_K E hf0
      have hmem : f ∈ v.asIdeal := by rw [hv_ideal, ← ker_evalPoint E h₁.1]; exact hfeq
      have hlt : v.valuation E.FunctionField (algebraMap E.CoordinateRing E.FunctionField f) < 1 :=
        (HeightOneSpectrum.valuation_lt_one_iff_mem v f).mpr hmem
      have hvne : v.valuation E.FunctionField (algebraMap E.CoordinateRing E.FunctionField f) ≠ 0 :=
        (Valuation.ne_zero_iff _).mpr hfK
      have hlog : (v.valuation E.FunctionField (algebraMap E.CoordinateRing E.FunctionField f)).log < 0 := by
        rw [← WithZero.exp_log hvne] at hlt
        exact WithZero.exp_lt_exp.mp hlt
      unfold ordFin
      rw [if_neg hfK]; omega
    have hfinish_of_x : ∀ P₁ : E.Point,
        (∃ (yQ : Ω) (hQ : E.Nonsingular x₀ yQ), P₁ + frobPtHom W P₁ = Affine.Point.some x₀ yQ hQ) →
        ∃ P : E.Point, P + frobPtHom W P = Affine.Point.some x₀ y₀ h₀ := by
      rintro P₁ ⟨yQ, hQ, hsum⟩
      have hsq : yQ ^ 2 = y₀ ^ 2 := by
        rw [(hE_eq_iff x₀ yQ).mp hQ.1, (hE_eq_iff x₀ y₀).mp h₀.1]
      have hfac : (yQ - y₀) * (yQ + y₀) = 0 := by linear_combination hsq
      rcases mul_eq_zero.mp hfac with hy1 | hy2
      · have hy : yQ = y₀ := sub_eq_zero.mp hy1
        subst hy; exact ⟨P₁, hsum⟩
      · have hy : yQ = -y₀ := eq_neg_of_add_eq_zero_left hy2
        subst hy
        refine ⟨-P₁, ?_⟩
        rw [map_neg, ← neg_add, hsum, Affine.Point.neg_some]
        have hnn : E.negY x₀ (-y₀) = y₀ := by rw [hE_negY, neg_neg]
        congr 1
    let P₁ : E.Point := Affine.Point.some x₁ y₁ h₁
    have hevX : evalPoint E h₁.1 (xR E) = x₁ := evalPoint_X E h₁.1
    have hevY : evalPoint E h₁.1 (yR E) = y₁ := evalPoint_Y E h₁.1
    have hsubp_R : ∀ a b : E.CoordinateRing, (a - b) ^ p = a ^ p - b ^ p := fun a b ↦ by
      simpa only [pow_one] using sub_pow_prime_pow 1 a b
    set D_R : E.CoordinateRing := xR E ^ p - xR E
    set N_R : E.CoordinateRing := yR E ^ p - yR E
    have hDK_eq : xK E ^ p - xK E = algebraMap E.CoordinateRing E.FunctionField D_R := by
      dsimp only [D_R]; rw [map_sub, map_pow]; rfl
    have hNK_eq : yK E ^ p - yK E = algebraMap E.CoordinateRing E.FunctionField N_R := by
      dsimp only [N_R]; rw [map_sub, map_pow]; rfl
    have hD_eval : evalPoint E h₁.1 D_R = x₁ ^ p - x₁ := by simp [D_R, hevX]
    have hN_eval : evalPoint E h₁.1 N_R = y₁ ^ p - y₁ := by simp [N_R, hevY]
    have hDR_ne : D_R ≠ 0 := fun h0 ↦ hne_DK (by rw [hDK_eq, h0, map_zero])
    by_cases hx₁p : x₁ ^ p = x₁
    · have hy₁_sq : (y₁ ^ p) ^ 2 = y₁ ^ 2 := by
        have h1 := (hE_eq_iff x₁ y₁).mp h₁.1
        have h2 := congrArg (· ^ p) h1
        have hadd : ∀ a b : Ω, (a + b) ^ p = a ^ p + b ^ p := fun a b ↦ add_pow_char a b p
        have ha4 : E.a₄ ^ p = E.a₄ := by
          change (algebraMap (ZMod p) Ω W.a₄) ^ p = algebraMap (ZMod p) Ω W.a₄
          rw [← map_pow, ZMod.pow_card]
        have ha6 : E.a₆ ^ p = E.a₆ := by
          change (algebraMap (ZMod p) Ω W.a₆) ^ p = algebraMap (ZMod p) Ω W.a₆
          rw [← map_pow, ZMod.pow_card]
        simp only [hadd, mul_pow, ha4, ha6] at h2
        have hp2' : (y₁ ^ 2) ^ p = (y₁ ^ p) ^ 2 := by rw [← pow_mul, mul_comm 2 p, pow_mul]
        have hp3' : (x₁ ^ 3) ^ p = (x₁ ^ p) ^ 3 := by rw [← pow_mul, mul_comm 3 p, pow_mul]
        rw [hp2', hp3', hx₁p] at h2
        rw [h2, ← h1]
      have hy₁_or : y₁ ^ p = -y₁ ∨ (y₁ ^ p = y₁ ∧ y₁ ≠ 0) := by
        have hfac : (y₁ ^ p + y₁) * (y₁ ^ p - y₁) = 0 := by linear_combination hy₁_sq
        rcases mul_eq_zero.mp hfac with h1 | h2
        · exact Or.inl (eq_neg_of_add_eq_zero_left h1)
        · by_cases hy0 : y₁ = 0
          · left; rw [hy0, zero_pow hp.ne_zero, neg_zero]
          · exact Or.inr ⟨sub_eq_zero.mp h2, hy0⟩
      rcases hy₁_or with hy₁_neg | ⟨hy₁_pos, hy₁_ne0⟩
      · exfalso
        have hordL_neg : ordFin E v ((yK E ^ p - yK E) / (xK E ^ p - xK E)) ≤ -1 := by
          by_cases hy0 : y₁ = 0
          · have hNR_ne : N_R ≠ 0 := by
              intro h0
              have h1 : yK E ^ p - yK E = 0 := by rw [hNK_eq, h0, map_zero]
              have h2 : yK E ^ p = yK E := sub_eq_zero.mp h1
              have h3 := congrArg (ordInf E) h2
              rw [ordInf_pow E (yK_ne_zero E) p, ordInf_yK E] at h3
              have := hp.two_le; omega
            have hx_sub_ne : xR E - algebraMap Ω E.CoordinateRing x₁ ≠ 0 := by
              intro h0
              have h1 := congrArg (algebraMap E.CoordinateRing E.FunctionField) h0
              simp only [map_sub, map_zero] at h1
              have h2 : xK E = algebraMap Ω E.FunctionField x₁ := sub_eq_zero.mp h1
              have h3 := congrArg (ordInf E) h2
              rw [ordInf_xK E] at h3
              by_cases hx10 : x₁ = 0
              · subst hx10; simp [ordInf] at h3
              · rw [ordInf_algebraMap_base E hx10] at h3; omega
            have hDR_fac : D_R = (xR E - algebraMap Ω E.CoordinateRing x₁) *
                ((xR E - algebraMap Ω E.CoordinateRing x₁) ^ (p - 1) - 1) := by
              have hsubp : (xR E - algebraMap Ω E.CoordinateRing x₁) ^ p =
                  xR E ^ p - algebraMap Ω E.CoordinateRing x₁ := by
                rw [hsubp_R, ← map_pow, hx₁p]
              have hpow : (xR E - algebraMap Ω E.CoordinateRing x₁) *
                  (xR E - algebraMap Ω E.CoordinateRing x₁) ^ (p - 1) =
                  (xR E - algebraMap Ω E.CoordinateRing x₁) ^ p := by
                rw [← pow_succ', Nat.sub_add_cancel hp.one_le]
              dsimp only [D_R]; rw [mul_sub, mul_one, hpow, hsubp]; ring
            have hNR_fac : N_R = yR E * (yR E ^ (p - 1) - 1) := by
              have hpow : yR E * yR E ^ (p - 1) = yR E ^ p := by
                rw [← pow_succ', Nat.sub_add_cancel hp.one_le]
              dsimp only [N_R]; rw [mul_sub, mul_one, hpow]
            have hu1_eval : evalPoint E h₁.1
                ((xR E - algebraMap Ω E.CoordinateRing x₁) ^ (p - 1) - 1) ≠ 0 := by
              rw [map_sub, map_pow, map_sub, map_one, hevX, AlgHom.commutes,
                Algebra.algebraMap_self, RingHom.id_apply, sub_self,
                zero_pow (Nat.sub_ne_zero_of_lt hp.one_lt), zero_sub]
              exact neg_ne_zero.mpr one_ne_zero
            have hu2_eval : evalPoint E h₁.1 (yR E ^ (p - 1) - 1) ≠ 0 := by
              rw [map_sub, map_pow, map_one, hevY, hy0,
                zero_pow (Nat.sub_ne_zero_of_lt hp.one_lt), zero_sub]
              exact neg_ne_zero.mpr one_ne_zero
            have hu1_ord : ordFin E v (algebraMap E.CoordinateRing E.FunctionField
                ((xR E - algebraMap Ω E.CoordinateRing x₁) ^ (p - 1) - 1)) = 0 :=
              hordFin_eq_zero_of_eval_ne _ hu1_eval
            have hu2_ord : ordFin E v (algebraMap E.CoordinateRing E.FunctionField
                (yR E ^ (p - 1) - 1)) = 0 :=
              hordFin_eq_zero_of_eval_ne _ hu2_eval
            have hEqR : yR E ^ 2 = (xR E - algebraMap Ω E.CoordinateRing x₁) *
                (xR E ^ 2 + algebraMap Ω E.CoordinateRing x₁ * xR E +
                  algebraMap Ω E.CoordinateRing (x₁ ^ 2 + E.a₄)) := by
              have hR := generic_equation_R E
              rw [hEa₁, hEa₂, hEa₃, map_zero] at hR
              have h1' := (hE_eq_iff x₁ y₁).mp h₁.1
              rw [hy0, zero_pow (by norm_num)] at h1'
              have h1R := congrArg (algebraMap Ω E.CoordinateRing) h1'
              simp only [map_add, map_mul, map_pow, map_zero] at h1R ⊢
              linear_combination hR - h1R
            have hfac_ne_eval : evalPoint E h₁.1
                (xR E ^ 2 + algebraMap Ω E.CoordinateRing x₁ * xR E +
                  algebraMap Ω E.CoordinateRing (x₁ ^ 2 + E.a₄)) ≠ 0 := by
              simp only [map_add, map_mul, map_pow, hevX, AlgHom.commutes,
                Algebra.algebraMap_self, RingHom.id_apply]
              have hns_y := (Affine.nonsingular_iff x₁ y₁).mp h₁
              rcases hns_y.2 with hpx | hpy
              · intro h3
                apply hpx
                rw [hEa₁, hEa₂]
                linear_combination -h3
              · rw [hEa₁, hEa₃, hy0] at hpy
                exact (hpy (by ring)).elim
            have hfac_ord := hordFin_eq_zero_of_eval_ne _ hfac_ne_eval
            have hord_x_eq : ordFin E v (algebraMap E.CoordinateRing E.FunctionField
                (xR E - algebraMap Ω E.CoordinateRing x₁)) =
                2 * ordFin E v (yK E) := by
              have hmul := congrArg (fun r ↦ ordFin E v (algebraMap E.CoordinateRing E.FunctionField r)) hEqR
              rw [map_pow, map_mul,
                show algebraMap E.CoordinateRing E.FunctionField (yR E) = yK E from rfl,
                ordFin_pow E v (yK_ne_zero E) 2,
                ordFin_mul E v (map_ne_zero_K E hx_sub_ne) (map_ne_zero_K E (fun h0 ↦ hfac_ne_eval (by rw [h0, map_zero]))),
                hfac_ord, add_zero] at hmul
              exact hmul.symm
            have hord_y_pos : 1 ≤ ordFin E v (yK E) :=
              hordFin_pos_of_eval_eq (yR E) (yR_ne_zero E) (by rw [hevY, hy0])
            have hord_D : ordFin E v (xK E ^ p - xK E) = 2 * ordFin E v (yK E) := by
              rw [hDK_eq, hDR_fac, map_mul,
                ordFin_mul E v (map_ne_zero_K E hx_sub_ne)
                  (map_ne_zero_K E fun h0 ↦ hu1_eval (by rw [h0, map_zero])),
                hu1_ord, add_zero, hord_x_eq]
            have hord_N : ordFin E v (yK E ^ p - yK E) = ordFin E v (yK E) := by
              rw [hNK_eq, hNR_fac, map_mul,
                ordFin_mul E v (map_ne_zero_K E (yR_ne_zero E))
                  (map_ne_zero_K E fun h0 ↦ hu2_eval (by rw [h0, map_zero])),
                hu2_ord, add_zero]; rfl
            rw [ordFin_div E v (by rw [hNK_eq]; exact map_ne_zero_K E hNR_ne) hne_DK, hord_N, hord_D]
            omega
          · have hN_ne : evalPoint E h₁.1 N_R ≠ 0 := by
              rw [hN_eval, hy₁_neg]
              intro h0; apply h2ne_Ω
              have : (2 : Ω) * y₁ = 0 := by linear_combination -h0
              exact (mul_eq_zero.mp this).resolve_right hy0
            have hN_ord : ordFin E v (yK E ^ p - yK E) = 0 := by
              rw [hNK_eq]; exact hordFin_eq_zero_of_eval_ne N_R hN_ne
            have hD_ord : 1 ≤ ordFin E v (xK E ^ p - xK E) := by
              rw [hDK_eq]; exact hordFin_pos_of_eval_eq D_R hDR_ne (by rw [hD_eval, hx₁p, sub_self])
            have hNK_ne : yK E ^ p - yK E ≠ 0 := by
              rw [hNK_eq]; exact map_ne_zero_K E (fun h0 ↦ hN_ne (by rw [h0, map_zero]))
            rw [ordFin_div E v hNK_ne hne_DK, hN_ord]; omega
        set L_K := (yK E ^ p - yK E) / (xK E ^ p - xK E)
        have hLK_ne : L_K ≠ 0 := by
          intro h0; rw [h0] at hordL_neg; simp [ordFin] at hordL_neg
        have hL2_ord : ordFin E v (L_K ^ 2) ≤ -2 := by
          rw [ordFin_pow E v hLK_ne 2]; omega
        have htail_le : (valFin E v).leOrd 0 (-(xK E ^ p) - xK E - algebraMap Ω E.FunctionField x₀) := by
          have h1 : (valFin E v).leOrd 0 (xK E ^ p) := by
            have : xK E ^ p = algebraMap E.CoordinateRing E.FunctionField (xR E ^ p) := by simp [xK]
            rw [this]; exact leOrd_fin_algebraMap E v _
          have h2 : (valFin E v).leOrd 0 (xK E) := leOrd_fin_algebraMap E v (xR E)
          have h3 : (valFin E v).leOrd 0 (algebraMap Ω E.FunctionField x₀) := (valFin E v).leOrd_base x₀
          exact (valFin E v).leOrd_sub ((valFin E v).leOrd_sub ((valFin E v).leOrd_neg h1) h2) h3
        have hu_eq : u = L_K ^ 2 + (-(xK E ^ p) - xK E - algebraMap Ω E.FunctionField x₀) := by
          dsimp only [u, xPlus, L_K]; ring
        have hu_ord := (valFin E v).ord_add_eq_of_leOrd (pow_ne_zero 2 hLK_ne)
          ((valFin E v).leOrd_of_le (by change ordFin E v (L_K ^ 2) + 1 ≤ 0; omega) htail_le)
        rw [← hu_eq] at hu_ord
        have hu_ord2 : ordFin E v u = ordFin E v (L_K ^ 2) := hu_ord.2
        omega
      · set numL : E.CoordinateRing :=
          (xR E ^ 2 + algebraMap Ω E.CoordinateRing x₁ * xR E +
            algebraMap Ω E.CoordinateRing (x₁ ^ 2 + E.a₄)) *
          ((yR E - algebraMap Ω E.CoordinateRing y₁) ^ (p - 1) - 1)
        set denL : E.CoordinateRing :=
          (yR E + algebraMap Ω E.CoordinateRing y₁) *
          ((xR E - algebraMap Ω E.CoordinateRing x₁) ^ (p - 1) - 1)
        have hdenL_eval : evalPoint E h₁.1 denL ≠ 0 := by
          simp only [denL, map_mul, map_add, map_sub, map_pow, map_one,
            hevX, hevY, AlgHom.commutes,
            Algebra.algebraMap_self, RingHom.id_apply, sub_self,
            zero_pow (Nat.sub_ne_zero_of_lt hp.one_lt), zero_sub]
          intro h0
          have h2y : (2 : Ω) * y₁ = 0 := by linear_combination -h0
          exact (mul_eq_zero.mp h2y).elim h2ne_Ω hy₁_ne0
        have hdenL_K_ne : algebraMap E.CoordinateRing E.FunctionField denL ≠ 0 :=
          map_ne_zero_K E (fun h0 ↦ hdenL_eval (by rw [h0, map_zero]))
        have hL_eq : (yK E ^ p - yK E) / (xK E ^ p - xK E) =
            algebraMap E.CoordinateRing E.FunctionField numL /
            algebraMap E.CoordinateRing E.FunctionField denL := by
          have hEqR : (yR E - algebraMap Ω E.CoordinateRing y₁) * (yR E + algebraMap Ω E.CoordinateRing y₁) =
              (xR E - algebraMap Ω E.CoordinateRing x₁) *
              (xR E ^ 2 + algebraMap Ω E.CoordinateRing x₁ * xR E +
                algebraMap Ω E.CoordinateRing (x₁ ^ 2 + E.a₄)) := by
            have hR := generic_equation_R E
            rw [hEa₁, hEa₂, hEa₃, map_zero] at hR
            have h1' := (hE_eq_iff x₁ y₁).mp h₁.1
            have h1R := congrArg (algebraMap Ω E.CoordinateRing) h1'
            simp only [map_add, map_mul, map_pow] at h1R ⊢
            linear_combination hR - h1R
          have hDR_fac : D_R = (xR E - algebraMap Ω E.CoordinateRing x₁) *
              ((xR E - algebraMap Ω E.CoordinateRing x₁) ^ (p - 1) - 1) := by
            have hsubp : (xR E - algebraMap Ω E.CoordinateRing x₁) ^ p =
                xR E ^ p - algebraMap Ω E.CoordinateRing x₁ := by
              rw [hsubp_R, ← map_pow, hx₁p]
            have hpow : (xR E - algebraMap Ω E.CoordinateRing x₁) *
                (xR E - algebraMap Ω E.CoordinateRing x₁) ^ (p - 1) =
                (xR E - algebraMap Ω E.CoordinateRing x₁) ^ p := by
              rw [← pow_succ', Nat.sub_add_cancel hp.one_le]
            dsimp only [D_R]; rw [mul_sub, mul_one, hpow, hsubp]; ring
          have hNR_fac : N_R = (yR E - algebraMap Ω E.CoordinateRing y₁) *
              ((yR E - algebraMap Ω E.CoordinateRing y₁) ^ (p - 1) - 1) := by
            have hsubp : (yR E - algebraMap Ω E.CoordinateRing y₁) ^ p =
                yR E ^ p - algebraMap Ω E.CoordinateRing y₁ := by
              rw [hsubp_R, ← map_pow, hy₁_pos]
            have hpow : (yR E - algebraMap Ω E.CoordinateRing y₁) *
                (yR E - algebraMap Ω E.CoordinateRing y₁) ^ (p - 1) =
                (yR E - algebraMap Ω E.CoordinateRing y₁) ^ p := by
              rw [← pow_succ', Nat.sub_add_cancel hp.one_le]
            dsimp only [N_R]; rw [mul_sub, mul_one, hpow, hsubp]; ring
          have hcross_R : N_R * denL = numL * D_R := by
            have hring : ∀ (a b c d e f : E.CoordinateRing),
                a * b = c * d → (a * e) * (b * f) = (d * e) * (c * f) := fun a b c d e f h ↦ by
              calc (a * e) * (b * f) = (a * b) * (e * f) := by ring
                _ = (c * d) * (e * f) := by rw [h]
                _ = (d * e) * (c * f) := by ring
            rw [hNR_fac, hDR_fac]
            exact hring _ _ _ _ _ _ hEqR
          have hcross_K : (yK E ^ p - yK E) * algebraMap E.CoordinateRing E.FunctionField denL =
              algebraMap E.CoordinateRing E.FunctionField numL * (xK E ^ p - xK E) := by
            rw [hNK_eq, hDK_eq]
            exact (map_mul (algebraMap E.CoordinateRing E.FunctionField) N_R denL).symm.trans
              ((congrArg (algebraMap E.CoordinateRing E.FunctionField) hcross_R).trans
                (map_mul (algebraMap E.CoordinateRing E.FunctionField) numL D_R))
          exact (div_eq_div_iff hne_DK hdenL_K_ne).mpr hcross_K
        set numU : E.CoordinateRing :=
          numL ^ 2 - (xR E ^ p + xR E + algebraMap Ω E.CoordinateRing x₀) * denL ^ 2
        have hu_frac : algebraMap E.CoordinateRing E.FunctionField denL ^ 2 * u =
            algebraMap E.CoordinateRing E.FunctionField numU := by
          have hxKp : xK E ^ p = algebraMap E.CoordinateRing E.FunctionField (xR E ^ p) := by
            rw [map_pow]; rfl
          have hxK0 : xK E = algebraMap E.CoordinateRing E.FunctionField (xR E) := rfl
          have hnumU_K : algebraMap E.CoordinateRing E.FunctionField numU =
              algebraMap E.CoordinateRing E.FunctionField numL ^ 2 -
              (xK E ^ p + xK E + algebraMap Ω E.FunctionField x₀) *
                algebraMap E.CoordinateRing E.FunctionField denL ^ 2 := by
            dsimp only [numU]
            rw [map_sub, map_pow]
            congr 1
            rw [map_mul, map_pow, map_add, map_add,
              ← hxKp, ← hxK0, ← IsScalarTower.algebraMap_apply]
          rw [hnumU_K]
          dsimp only [u, xPlus]
          rw [hL_eq]
          field_simp [hdenL_K_ne]
          ring
        have hden2_ord : ordFin E v (algebraMap E.CoordinateRing E.FunctionField denL ^ 2) = 0 := by
          rw [ordFin_pow E v hdenL_K_ne 2, hordFin_eq_zero_of_eval_ne denL hdenL_eval, mul_zero]
        have hnumU_pos : 0 < ordFin E v (algebraMap E.CoordinateRing E.FunctionField numU) := by
          rw [← hu_frac, ordFin_mul E v (pow_ne_zero 2 hdenL_K_ne) hu_ordInf.1, hden2_ord, zero_add]
          exact hv_pos
        have hnumU_eval : evalPoint E h₁.1 numU = 0 := heval_zero_of_pos numU hnumU_pos
        have hslope_eq : evalPoint E h₁.1 numL / evalPoint E h₁.1 denL =
            E.slope x₁ x₁ y₁ y₁ := by
          have hy1_ne_neg : y₁ ≠ E.negY x₁ y₁ := by
            rw [hE_negY]; intro h; apply h2ne_Ω
            have : (2 : Ω) * y₁ = 0 := by linear_combination h
            exact (mul_eq_zero.mp this).resolve_right hy₁_ne0
          rw [Affine.slope_of_Y_ne rfl hy1_ne_neg, Affine.negY, hEa₁, hEa₂, hEa₃]
          simp only [numL, denL, map_mul, map_add, map_sub, map_pow, map_one,
            hevX, hevY, AlgHom.commutes,
            Algebra.algebraMap_self, RingHom.id_apply, sub_self,
            zero_pow (Nat.sub_ne_zero_of_lt hp.one_lt), zero_sub,
            zero_mul, mul_zero, sub_zero, add_zero, sub_neg_eq_add]
          have h2y_ne : y₁ + y₁ ≠ 0 := fun h ↦ h2ne_Ω
            ((mul_eq_zero.mp (by linear_combination h : (2 : Ω) * y₁ = 0)).resolve_right hy₁_ne0)
          have hden_ne' : (y₁ + y₁) * -1 ≠ 0 := mul_ne_zero h2y_ne (neg_ne_zero.mpr one_ne_zero)
          rw [div_eq_div_iff hden_ne' h2y_ne]; ring
        have haddX_eq : E.addX x₁ x₁ (E.slope x₁ x₁ y₁ y₁) = x₀ := by
          rw [← hslope_eq]
          unfold Affine.addX
          rw [hEa₁, hEa₂]
          simp only [numU, map_sub, map_mul, map_pow, map_add, hevX,
            AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, hx₁p] at hnumU_eval
          simp only [zero_mul, add_zero, sub_zero]
          have hd2 : evalPoint E h₁.1 denL ^ 2 ≠ 0 := pow_ne_zero 2 hdenL_eval
          rw [div_pow, sub_sub, sub_eq_iff_eq_add, div_eq_iff hd2]
          linear_combination hnumU_eval
        have hπP₁ : frobPtHom W P₁ = P₁ := by
          dsimp only [P₁]; rw [frobPtHom_some]; congr 1
        have hnot_neg : ¬(x₁ = x₁ ∧ y₁ = E.negY x₁ y₁) := by
          rw [hE_negY]; rintro ⟨_, h⟩; apply h2ne_Ω
          have : (2 : Ω) * y₁ = 0 := by linear_combination h
          exact (mul_eq_zero.mp this).resolve_right hy₁_ne0
        refine hfinish_of_x P₁ ⟨E.addY x₁ x₁ y₁ (E.slope x₁ x₁ y₁ y₁), ?_, ?_⟩
        · rw [← haddX_eq]; exact Affine.nonsingular_add h₁ h₁ hnot_neg
        · rw [hπP₁]; dsimp only [P₁]
          rw [Affine.Point.add_some hnot_neg]
          congr 1
    · have hD_ne : evalPoint E h₁.1 D_R ≠ 0 := by
        rw [hD_eval]; exact sub_ne_zero.mpr hx₁p
      set numU : E.CoordinateRing :=
        N_R ^ 2 - (xR E ^ p + xR E + algebraMap Ω E.CoordinateRing x₀) * D_R ^ 2
      have hu_frac : algebraMap E.CoordinateRing E.FunctionField D_R ^ 2 * u =
          algebraMap E.CoordinateRing E.FunctionField numU := by
        have hxKp : xK E ^ p = algebraMap E.CoordinateRing E.FunctionField (xR E ^ p) := by
          rw [map_pow]; rfl
        have hxK0 : xK E = algebraMap E.CoordinateRing E.FunctionField (xR E) := rfl
        have hnumU_K : algebraMap E.CoordinateRing E.FunctionField numU =
            (yK E ^ p - yK E) ^ 2 -
            (xK E ^ p + xK E + algebraMap Ω E.FunctionField x₀) * (xK E ^ p - xK E) ^ 2 := by
          dsimp only [numU]
          rw [map_sub, map_pow]
          congr 1
          · rw [← hNK_eq]
          · rw [map_mul, map_pow, map_add, map_add,
              ← hxKp, ← hxK0, ← IsScalarTower.algebraMap_apply, ← hDK_eq]
        rw [hnumU_K, ← hDK_eq]
        dsimp only [u, xPlus]
        field_simp [hne_DK]
        ring
      have hD2_ord : ordFin E v (algebraMap E.CoordinateRing E.FunctionField D_R ^ 2) = 0 := by
        rw [ordFin_pow E v (map_ne_zero_K E hDR_ne) 2, hordFin_eq_zero_of_eval_ne D_R hD_ne, mul_zero]
      have hnumU_pos : 0 < ordFin E v (algebraMap E.CoordinateRing E.FunctionField numU) := by
        rw [← hu_frac, ordFin_mul E v (pow_ne_zero 2 (map_ne_zero_K E hDR_ne)) hu_ordInf.1,
          hD2_ord, zero_add]
        exact hv_pos
      have hnumU_eval : evalPoint E h₁.1 numU = 0 := heval_zero_of_pos numU hnumU_pos
      have haddX_eq : E.addX x₁ (x₁ ^ p) (E.slope x₁ (x₁ ^ p) y₁ (y₁ ^ p)) = x₀ := by
        have hne_sym : x₁ ≠ x₁ ^ p := fun h ↦ hx₁p h.symm
        rw [Affine.slope_of_X_ne hne_sym]
        unfold Affine.addX
        rw [hEa₁, hEa₂]
        simp only [numU, N_R, D_R, map_sub, map_mul, map_pow, map_add,
          hevX, hevY, AlgHom.commutes,
          Algebra.algebraMap_self, RingHom.id_apply] at hnumU_eval
        have hne' : x₁ - x₁ ^ p ≠ 0 := sub_ne_zero.mpr hne_sym
        have hne2 : (x₁ - x₁ ^ p) ^ 2 ≠ 0 := pow_ne_zero 2 hne'
        simp only [zero_mul, add_zero, sub_zero]
        rw [div_pow, sub_sub, sub_eq_iff_eq_add, div_eq_iff hne2]
        linear_combination hnumU_eval
      obtain ⟨hns_π, hπ_eq⟩ := frob_iter_some W 1 h₁
      have hns_π' : E.Nonsingular (x₁ ^ p) (y₁ ^ p) := by simpa only [pow_one] using hns_π
      have hπ_eq' : frobPtHom W P₁ = Affine.Point.some (x₁ ^ p) (y₁ ^ p) hns_π' := by
        change (frobPtHom W)^[1] (Affine.Point.some x₁ y₁ h₁) = _
        rw [hπ_eq]; congr 1 <;> rw [pow_one]
      have hnot_neg : ¬(x₁ = x₁ ^ p ∧ y₁ = E.negY (x₁ ^ p) (y₁ ^ p)) := fun ⟨h, _⟩ ↦ hx₁p h.symm
      refine hfinish_of_x P₁ ⟨E.addY x₁ (x₁ ^ p) y₁ (E.slope x₁ (x₁ ^ p) y₁ (y₁ ^ p)), ?_, ?_⟩
      · rw [← haddX_eq]; exact Affine.nonsingular_add h₁ hns_π' hnot_neg
      · rw [hπ_eq']
        dsimp only [P₁]
        rw [Affine.Point.add_some hnot_neg]
        congr 1

/-- For short Weierstrass `W` over `ZMod p` (`p ≠ 2`), `#Fix_2 = (p + 1 - a_p)(p + 1 + a_p)`. -/
lemma card_fix2_eq (hp2 : p ≠ 2) (W : WeierstrassCurve (ZMod p)) [W.IsElliptic]
    (ha₁ : W.a₁ = 0) (ha₂ : W.a₂ = 0) (ha₃ : W.a₃ = 0) :
    let Ω := AlgebraicClosure (ZMod p)
    let E : WeierstrassCurve.Affine Ω := W.toAffine.baseChange Ω
    let N₁ : ℤ := (Nat.card W.toAffine.Point : ℤ)
    let a_p : ℤ := (p : ℤ) + 1 - N₁
    (Nat.card {P₀ : E.Point // (frobPtHom W)^[2] P₀ = P₀} : ℤ) =
      ((p : ℤ) + 1 - a_p) * ((p : ℤ) + 1 + a_p) := by
  have hp : p.Prime := hpFact.out
  have h2ne_F : (2 : ZMod p) ≠ 0 := fun h0 ↦
    hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 p).mp h0))
  let Ω := AlgebraicClosure (ZMod p)
  let E : WeierstrassCurve.Affine Ω := W.toAffine.baseChange Ω
  have _ : E.IsElliptic := baseChange_isElliptic_algClosure W
  have _ : CharP Ω p := charP_of_injective_algebraMap (algebraMap (ZMod p) Ω).injective p
  have _ : CharP E.CoordinateRing p :=
    charP_of_injective_algebraMap (algebraMap Ω E.CoordinateRing).injective p
  have _ : CharP E.FunctionField p :=
    charP_of_injective_algebraMap (algebraMap Ω E.FunctionField).injective p
  have _ : IsDedekindDomain E.CoordinateRing := isDedekindDomain_coordinateRing E
  have h2ne_Ω : (2 : Ω) ≠ 0 := by
    intro h0; apply h2ne_F; apply (algebraMap (ZMod p) Ω).injective
    simpa [map_ofNat] using h0
  have hEa₁ : E.a₁ = 0 := by change algebraMap (ZMod p) Ω W.a₁ = 0; rw [ha₁, map_zero]
  have hEa₂ : E.a₂ = 0 := by change algebraMap (ZMod p) Ω W.a₂ = 0; rw [ha₂, map_zero]
  have hEa₃ : E.a₃ = 0 := by change algebraMap (ZMod p) Ω W.a₃ = 0; rw [ha₃, map_zero]
  have hE_eq_iff : ∀ x y : Ω, E.Equation x y ↔ y ^ 2 = x ^ 3 + E.a₄ * x + E.a₆ := fun x y ↦ by
    rw [Affine.equation_iff, hEa₁, hEa₂, hEa₃]; simp
  have hE_negY : ∀ x y : Ω, E.negY x y = -y := fun x y ↦ by
    unfold Affine.negY; rw [hEa₁, hEa₃]; simp
  have hW_eq_iff : ∀ x y : ZMod p, W.toAffine.Equation x y ↔ y ^ 2 = x ^ 3 + W.a₄ * x + W.a₆ := fun x y ↦ by
    rw [Affine.equation_iff]
    change y ^ 2 + W.a₁ * x * y + W.a₃ * y = x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆ ↔ _
    rw [ha₁, ha₂, ha₃]; simp
  let Fix1 : AddSubgroup E.Point :=
    { carrier := {P₀ : E.Point | frobPtHom W P₀ = P₀}
      zero_mem' := map_zero _
      add_mem' := fun {a b} ha hb ↦ by change frobPtHom W (a + b) = a + b; rw [map_add, ha, hb]
      neg_mem' := fun {a} ha ↦ by change frobPtHom W (-a) = -a; rw [map_neg, ha] }
  let Fix2 : AddSubgroup E.Point :=
    { carrier := {P₀ : E.Point | frobPtHom W (frobPtHom W P₀) = P₀}
      zero_mem' := by simp
      add_mem' := fun {a b} ha hb ↦ by
        change frobPtHom W (frobPtHom W (a + b)) = a + b
        rw [map_add, map_add, ha, hb]
      neg_mem' := fun {a} ha ↦ by
        change frobPtHom W (frobPtHom W (-a)) = -a
        rw [map_neg, map_neg, ha] }
  have hFix2_fin : Finite Fix2 := by
    have h := (ptH_frob_sub_generic_eq W (k := 2) (by norm_num)).1
    exact h
  have hFix1_fin : Finite Fix1 := by
    have h := (ptH_frob_sub_generic_eq W (k := 1) le_rfl).1
    exact h
  let _ : Fintype Fix2 := Fintype.ofFinite Fix2
  let _ : Fintype Fix1 := Fintype.ofFinite Fix1
  let Φ : Fix2 →+ Fix1 :=
    { toFun := fun P₀ ↦ ⟨P₀.1 + frobPtHom W P₀.1, by
        change frobPtHom W (P₀.1 + frobPtHom W P₀.1) = P₀.1 + frobPtHom W P₀.1
        rw [map_add, P₀.2, add_comm]⟩
      map_zero' := Subtype.ext (by simp)
      map_add' := fun P₁ P₂ ↦ Subtype.ext (by
        change P₁.1 + P₂.1 + frobPtHom W (P₁.1 + P₂.1) = (P₁.1 + frobPtHom W P₁.1) + (P₂.1 + frobPtHom W P₂.1)
        rw [map_add]; abel) }
  -- Step 1: Count `Φ.ker` using a quadratic twist over `ZMod p`!
  have hker_card : (Nat.card Φ.ker : ℤ) + (Nat.card W.toAffine.Point : ℤ) = 2 * (p : ℤ) + 2 := by
    obtain ⟨u, hu0, hu_nsq⟩ := exists_nonSquare_zmod (p := p) hp2
    have hdeg2 : (X ^ 2 - C (algebraMap (ZMod p) Ω u) : Polynomial Ω).degree ≠ 0 := by
      have hdeg : (X ^ 2 - C (algebraMap (ZMod p) Ω u) : Polynomial Ω).degree = 2 := by
        rw [degree_sub_eq_left_of_degree_lt]
        · rw [degree_X_pow]; rfl
        · exact lt_of_le_of_lt degree_C_le (by rw [degree_X_pow]; decide)
      rw [hdeg]; decide
    obtain ⟨s, hs⟩ := IsAlgClosed.exists_root (X ^ 2 - C (algebraMap (ZMod p) Ω u) : Polynomial Ω) hdeg2
    have hs_sq : s ^ 2 = algebraMap (ZMod p) Ω u := by
      rw [IsRoot.def, eval_sub, eval_pow, eval_X, eval_C] at hs
      exact sub_eq_zero.mp hs
    have hs0 : s ≠ 0 := fun h0 ↦ hu0 ((algebraMap (ZMod p) Ω).injective (by
      rw [← hs_sq, h0, zero_pow (by norm_num), map_zero]))
    have hs_frob : s ^ p = -s := by
      have hsq : (s ^ p) ^ 2 = s ^ 2 := by
        rw [← pow_mul, mul_comm p 2, pow_mul, hs_sq, ← map_pow, ZMod.pow_card]
      have hfac : (s ^ p - s) * (s ^ p + s) = 0 := by linear_combination hsq
      rcases mul_eq_zero.mp hfac with h1 | h2
      · exfalso
        have hsp : s ^ p = s := sub_eq_zero.mp h1
        obtain ⟨t, rfl⟩ := (mem_range_iff_pow_card_eq (ZMod p) s).mp (by rwa [ZMod.card])
        apply hu_nsq t
        apply (algebraMap (ZMod p) Ω).injective
        rw [map_pow, hs_sq]
      · exact eq_neg_of_add_eq_zero_left h2
    -- Bijection between `Φ.ker` and `Option {xy : ZMod p × ZMod p // u * xy.2 ^ 2 = xy.1 ^ 3 + W.a₄ * xy.1 + W.a₆}`
    let Tw := {xy : ZMod p × ZMod p // u * xy.2 ^ 2 = xy.1 ^ 3 + W.a₄ * xy.1 + W.a₆}
    let eKer : Φ.ker ≃ Option Tw :=
      { toFun := fun ⟨⟨P₀, hP₂⟩, hker0⟩ ↦
          match hP : P₀ with
          | .zero => none
          | .some x₀ y₀ h₀ =>
            have hanti : frobPtHom W (Affine.Point.some x₀ y₀ h₀) = -(Affine.Point.some x₀ y₀ h₀) := by
              have h0' : Affine.Point.some x₀ y₀ h₀ + frobPtHom W (Affine.Point.some x₀ y₀ h₀) = 0 :=
                congrArg (fun z : Fix1 ↦ z.1) (show Φ ⟨Affine.Point.some x₀ y₀ h₀, hP₂⟩ = 0 from hker0)
              exact eq_neg_of_add_eq_zero_right h0'
            have hxy : x₀ ^ p = x₀ ∧ y₀ ^ p = -y₀ := by
              rw [frobPtHom_some, Affine.Point.neg_some] at hanti
              injection hanti with hx hy
              rw [hE_negY] at hy
              exact ⟨hx, hy⟩
            have hxF := (mem_range_iff_pow_card_eq (ZMod p) x₀).mp (by rw [ZMod.card]; exact hxy.1)
            have hyF := (mem_range_iff_pow_card_eq (ZMod p) (y₀ / s)).mp (by
              rw [ZMod.card, div_pow, hxy.2, hs_frob, neg_div_neg_eq])
            some ⟨(hxF.choose, hyF.choose), by
              apply (algebraMap (ZMod p) Ω).injective
              simp only [map_add, map_mul, map_pow]
              rw [hxF.choose_spec, ← hs_sq]
              have hy_eq : s * algebraMap (ZMod p) Ω hyF.choose = y₀ := by
                rw [hyF.choose_spec, mul_div_cancel₀ _ hs0]
              have hEq0 := (hE_eq_iff x₀ y₀).mp h₀.1
              have hsq' : s ^ 2 * (algebraMap (ZMod p) Ω hyF.choose) ^ 2 = y₀ ^ 2 := by
                rw [← mul_pow, hy_eq]
              rw [hsq']
              exact hEq0⟩
        invFun := fun o ↦
          match o with
          | none => 0
          | some ⟨⟨x, y⟩, hxy⟩ =>
            let x₀ := algebraMap (ZMod p) Ω x
            let y₀ := s * algebraMap (ZMod p) Ω y
            have hEq0 : E.Equation x₀ y₀ := by
              rw [hE_eq_iff]
              have hmap := congrArg (algebraMap (ZMod p) Ω) hxy
              simp only [map_add, map_mul, map_pow] at hmap
              dsimp only [x₀, y₀]
              rw [mul_pow, hs_sq]
              exact hmap
            have hns0 : E.Nonsingular x₀ y₀ :=
              (Affine.equation_iff_nonsingular_of_Δ_ne_zero E.isUnit_Δ.ne_zero).mp hEq0
            have hanti : frobPtHom W (Affine.Point.some x₀ y₀ hns0) = -(Affine.Point.some x₀ y₀ hns0) := by
              rw [frobPtHom_some, Affine.Point.neg_some]
              have hx' : x₀ ^ p = x₀ := by dsimp only [x₀]; rw [← map_pow, ZMod.pow_card]
              have hy' : y₀ ^ p = E.negY x₀ y₀ := by
                rw [hE_negY]; dsimp only [y₀]; rw [mul_pow, hs_frob, ← map_pow, ZMod.pow_card]; ring
              congr 1
            have hfix2 : frobPtHom W (frobPtHom W (Affine.Point.some x₀ y₀ hns0)) =
                Affine.Point.some x₀ y₀ hns0 := by
              rw [hanti, map_neg, hanti, neg_neg]
            ⟨⟨Affine.Point.some x₀ y₀ hns0, hfix2⟩, Subtype.ext (by
              change Affine.Point.some x₀ y₀ hns0 + frobPtHom W (Affine.Point.some x₀ y₀ hns0) = 0
              rw [hanti, add_neg_cancel])⟩
        left_inv := fun ⟨⟨P₀, hP₂⟩, hker0⟩ ↦ by
          cases P₀ with
          | zero => rfl
          | some x₀ y₀ h₀ =>
            apply Subtype.ext; apply Subtype.ext
            dsimp only
            have hanti : frobPtHom W (Affine.Point.some x₀ y₀ h₀) = -(Affine.Point.some x₀ y₀ h₀) := by
              have h0' : Affine.Point.some x₀ y₀ h₀ + frobPtHom W (Affine.Point.some x₀ y₀ h₀) = 0 :=
                congrArg (fun z : Fix1 ↦ z.1) (show Φ ⟨Affine.Point.some x₀ y₀ h₀, hP₂⟩ = 0 from hker0)
              exact eq_neg_of_add_eq_zero_right h0'
            have hxy : x₀ ^ p = x₀ ∧ y₀ ^ p = -y₀ := by
              rw [frobPtHom_some, Affine.Point.neg_some] at hanti
              injection hanti with hx hy
              rw [hE_negY] at hy
              exact ⟨hx, hy⟩
            have hxF := (mem_range_iff_pow_card_eq (ZMod p) x₀).mp (by rw [ZMod.card]; exact hxy.1)
            have hyF := (mem_range_iff_pow_card_eq (ZMod p) (y₀ / s)).mp (by
              rw [ZMod.card, div_pow, hxy.2, hs_frob, neg_div_neg_eq])
            have hx_eq : algebraMap (ZMod p) Ω hxF.choose = x₀ := hxF.choose_spec
            have hy_eq : s * algebraMap (ZMod p) Ω hyF.choose = y₀ := by
              rw [hyF.choose_spec, mul_div_cancel₀ _ hs0]
            congr 1
        right_inv := fun o ↦ by
          cases o with
          | none => rfl
          | some p0 =>
            rcases p0 with ⟨⟨x, y⟩, hxy⟩
            dsimp only
            congr 1; apply Subtype.ext; apply Prod.ext
            · apply (algebraMap (ZMod p) Ω).injective
              exact ((mem_range_iff_pow_card_eq (ZMod p) (algebraMap (ZMod p) Ω x)).mp
                (by rw [ZMod.card, ← map_pow, ZMod.pow_card])).choose_spec
            · apply (algebraMap (ZMod p) Ω).injective
              have h1 := ((mem_range_iff_pow_card_eq (ZMod p)
                ((s * algebraMap (ZMod p) Ω y) / s)).mp (by
                  rw [ZMod.card, mul_div_cancel_left₀ _ hs0, ← map_pow, ZMod.pow_card])).choose_spec
              rw [h1, mul_div_cancel_left₀ _ hs0] }
    let Orig := {xy : ZMod p × ZMod p // xy.2 ^ 2 = xy.1 ^ 3 + W.a₄ * xy.1 + W.a₆}
    let eOrig : W.toAffine.Point ≃ Option Orig :=
      { toFun := fun P ↦
          match P with
          | .zero => none
          | .some x y h => some ⟨(x, y), (hW_eq_iff x y).mp h.1⟩
        invFun := fun o ↦
          match o with
          | none => 0
          | some ⟨⟨x, y⟩, hxy⟩ =>
            Affine.Point.some x y
              ((Affine.equation_iff_nonsingular_of_Δ_ne_zero W.isUnit_Δ.ne_zero).mp
                ((hW_eq_iff x y).mpr hxy))
        left_inv := fun P ↦ by cases P with | zero => rfl | some x y h => rfl
        right_inv := fun o ↦ by cases o with | none => rfl | some p0 => rcases p0 with ⟨⟨x, y⟩, hxy⟩; rfl }
    have hcard_Tw : Fintype.card Tw =
        ∑ x : ZMod p, Fintype.card {y : ZMod p // u * y ^ 2 = x ^ 3 + W.a₄ * x + W.a₆} := by
      let eSigma : Tw ≃ Σ x : ZMod p, {y : ZMod p // u * y ^ 2 = x ^ 3 + W.a₄ * x + W.a₆} :=
        { toFun := fun ⟨⟨x, y⟩, h⟩ ↦ ⟨x, ⟨y, h⟩⟩
          invFun := fun ⟨x, ⟨y, h⟩⟩ ↦ ⟨(x, y), h⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      rw [Fintype.card_congr eSigma, Fintype.card_sigma]
    have hcard_Orig : Fintype.card Orig =
        ∑ x : ZMod p, Fintype.card {y : ZMod p // y ^ 2 = x ^ 3 + W.a₄ * x + W.a₆} := by
      let eSigma : Orig ≃ Σ x : ZMod p, {y : ZMod p // y ^ 2 = x ^ 3 + W.a₄ * x + W.a₆} :=
        { toFun := fun ⟨⟨x, y⟩, h⟩ ↦ ⟨x, ⟨y, h⟩⟩
          invFun := fun ⟨x, ⟨y, h⟩⟩ ↦ ⟨(x, y), h⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      rw [Fintype.card_congr eSigma, Fintype.card_sigma]
    have hsum_nat : Fintype.card Orig + Fintype.card Tw = 2 * p := by
      rw [hcard_Orig, hcard_Tw, ← Finset.sum_add_distrib]
      have hconst : ∀ x : ZMod p,
          Fintype.card {y : ZMod p // y ^ 2 = x ^ 3 + W.a₄ * x + W.a₆} +
          Fintype.card {y : ZMod p // u * y ^ 2 = x ^ 3 + W.a₄ * x + W.a₆} = 2 :=
        fun x ↦ card_sq_plus_twist hp2 hu0 hu_nsq (x ^ 3 + W.a₄ * x + W.a₆)
      rw [Finset.sum_congr rfl fun x _ ↦ hconst x, Finset.sum_const, Finset.card_univ, ZMod.card]
      ring
    have hk1 : Nat.card Φ.ker = Fintype.card Tw + 1 := by
      rw [Nat.card_congr eKer, Nat.card_eq_fintype_card, Fintype.card_option]
    have hk2 : Nat.card W.toAffine.Point = Fintype.card Orig + 1 := by
      rw [Nat.card_congr eOrig, Nat.card_eq_fintype_card, Fintype.card_option]
    omega
  -- Step 2: Surjectivity of `Φ : Fix2 →+ Fix1` from `frob_add_id_surj`!
  have hΦ_surj : Function.Surjective Φ := by
    rintro ⟨Q₀, hQ₀⟩
    obtain ⟨P₁, hP₁⟩ := frob_add_id_surj hp2 W ha₁ ha₂ ha₃ Q₀
    have hfix2 : frobPtHom W (frobPtHom W P₁) = P₁ := by
      have h1 : frobPtHom W P₁ + frobPtHom W (frobPtHom W P₁) = Q₀ := by
        rw [← map_add, hP₁]; exact hQ₀
      have h2 : frobPtHom W (frobPtHom W P₁) + frobPtHom W P₁ = P₁ + frobPtHom W P₁ := by
        rw [add_comm, h1, hP₁]
      exact add_right_cancel h2
    exact ⟨⟨P₁, hfix2⟩, Subtype.ext hP₁⟩
  -- Step 3: First isomorphism theorem gives `#Fix2 = #Φ.ker * #Fix1`!
  have hcard_prod : Nat.card Fix2 = Nat.card Φ.ker * Nat.card Fix1 := by
    have h1 := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup Φ.ker
    have h2 : Nat.card (Fix2 ⧸ Φ.ker) = Nat.card Fix1 :=
      Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective Φ hΦ_surj).toEquiv
    rw [h2, mul_comm] at h1
    exact h1
  have hFix1_eq : Nat.card Fix1 = Nat.card W.toAffine.Point := card_fix1_eq W
  have hcard_z : (Nat.card Fix2 : ℤ) = (Nat.card Φ.ker : ℤ) * (Nat.card W.toAffine.Point : ℤ) := by
    rw [hcard_prod, hFix1_eq]; push_cast; rfl
  have hFix2_cast : Nat.card {P₀ : E.Point // (frobPtHom W)^[2] P₀ = P₀} = Nat.card Fix2 := rfl
  dsimp only
  rw [hFix2_cast, hcard_z]
  have hker_eq : (Nat.card Φ.ker : ℤ) = 2 * (p : ℤ) + 2 - (Nat.card W.toAffine.Point : ℤ) := by
    linarith
  rw [hker_eq]
  ring

end CardEp2

section ConstOfZeroHeight

/-- If `poleDeg E u = 0`, then `u` is a constant in `Ω`. -/
lemma eq_const_of_poleDeg_zero {Ω : Type*} [Field Ω] [IsAlgClosed Ω]
    (E : WeierstrassCurve.Affine Ω) [E.IsElliptic] {u : E.FunctionField}
    (hu : poleDeg E u = 0) :
    ∃ c : Ω, u = algebraMap Ω E.FunctionField c := by
  by_cases hu0 : u = 0
  · exact ⟨0, by rw [hu0, map_zero]⟩
  · have _ : IsDedekindDomain E.CoordinateRing := isDedekindDomain_coordinateRing E
    have hfin_nonneg : ∀ v : HeightOneSpectrum E.CoordinateRing, 0 ≤ (valFin E v).pole u :=
      fun v ↦ (valFin E v).pole_nonneg u
    have hinf_nonneg : 0 ≤ (valInf E).pole u := (valInf E).pole_nonneg u
    have hsum_nonneg : 0 ≤ ∑ᶠ v : HeightOneSpectrum E.CoordinateRing, (valFin E v).pole u :=
      finsum_nonneg hfin_nonneg
    unfold poleDeg at hu
    have hinf_zero : (valInf E).pole u = 0 := by omega
    have hsum_zero : (∑ᶠ v : HeightOneSpectrum E.CoordinateRing, (valFin E v).pole u) = 0 := by omega
    have hfin_zero : ∀ v : HeightOneSpectrum E.CoordinateRing, (valFin E v).pole u = 0 := by
      intro v
      by_contra hne
      have hpos : 0 < (valFin E v).pole u := lt_of_le_of_ne (hfin_nonneg v) (Ne.symm hne)
      rw [finsum_eq_sum_of_support_subset _ (fun w hw ↦
        (pole_fin_support_finite E u).mem_toFinset.mpr hw)] at hsum_zero
      have hv_mem : v ∈ (pole_fin_support_finite E u).toFinset :=
        (pole_fin_support_finite E u).mem_toFinset.mpr hne
      have hle : (valFin E v).pole u ≤
          ∑ w ∈ (pole_fin_support_finite E u).toFinset, (valFin E w).pole u :=
        Finset.single_le_sum (fun w _ ↦ hfin_nonneg w) hv_mem
      omega
    have hval_le_one : ∀ v : HeightOneSpectrum E.CoordinateRing,
        v.valuation E.FunctionField u ≤ 1 := by
      intro v
      have hp0 := hfin_zero v
      unfold ValOrd.pole at hp0
      rw [if_neg hu0] at hp0
      have hord_ge : 0 ≤ ordFin E v u := by
        change max 0 (-ordFin E v u) = 0 at hp0
        have := le_max_right (0 : ℤ) (-ordFin E v u)
        omega
      unfold ordFin at hord_ge
      rw [if_neg hu0] at hord_ge
      have hlog : (v.valuation E.FunctionField u).log ≤ 0 := by omega
      have hvne : v.valuation E.FunctionField u ≠ 0 := (Valuation.ne_zero_iff _).mpr hu0
      rw [← WithZero.exp_log hvne]
      exact WithZero.exp_le_exp.mpr hlog
    obtain ⟨r, hr⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one (R := E.CoordinateRing) (K := E.FunctionField) u hval_le_one
    have hr0 : r ≠ 0 := fun h0 ↦ hu0 (by rw [← hr, h0, map_zero])
    have hinf_ge : 0 ≤ ordInf E u := by
      unfold ValOrd.pole at hinf_zero
      rw [if_neg hu0] at hinf_zero
      change max 0 (-ordInf E u) = 0 at hinf_zero
      have := le_max_right (0 : ℤ) (-ordInf E u)
      omega
    rw [← hr, ordInf_algebraMap E hr0] at hinf_ge
    have hdeg0 : degR E r = 0 := by omega
    obtain ⟨p₁, q₁, hr_eq⟩ := CoordinateRing.exists_smul_basis_eq r
    have hnorm_ne : Algebra.norm (Polynomial Ω) r ≠ 0 := norm_ne_zero_of_ne_zero E hr0
    have hdeg_eq : (Algebra.norm (Polynomial Ω) r).degree = (0 : WithBot ℕ) := by
      rw [degree_eq_natDegree hnorm_ne]; exact_mod_cast hdeg0
    rw [← hr_eq, CoordinateRing.degree_norm_smul_basis] at hdeg_eq
    have hq_le : 2 • q₁.degree + 3 ≤ (0 : WithBot ℕ) := (le_max_right _ _).trans hdeg_eq.le
    have hq0 : q₁ = 0 := by
      by_contra hqne
      have hqd : (0 : WithBot ℕ) ≤ q₁.degree := Polynomial.zero_le_degree_iff.mpr hqne
      cases hq : q₁.degree with
      | bot => exact hqne (Polynomial.degree_eq_bot.mp hq)
      | coe d =>
        rw [hq] at hq_le
        change WithBot.some (2 * d + 3) ≤ WithBot.some 0 at hq_le
        have := WithBot.coe_le_coe.mp hq_le
        omega
    have hp_le : 2 • p₁.degree ≤ (0 : WithBot ℕ) := (le_max_left _ _).trans hdeg_eq.le
    have hp_deg0 : p₁.degree ≤ 0 := by
      cases hp1 : p₁.degree with
      | bot => exact bot_le
      | coe d =>
        rw [hp1] at hp_le
        change WithBot.some (2 * d) ≤ WithBot.some 0 at hp_le
        have := WithBot.coe_le_coe.mp hp_le
        have hd0 : d = 0 := by omega
        subst hd0; exact le_rfl
    have hp_eq : p₁ = C (p₁.coeff 0) := Polynomial.eq_C_of_degree_le_zero hp_deg0
    refine ⟨p₁.coeff 0, ?_⟩
    have hr_c : r = algebraMap Ω E.CoordinateRing (p₁.coeff 0) := by
      rw [← hr_eq, hq0, zero_smul, add_zero]
      conv_lhs => rw [hp_eq]
      simp [CoordinateRing.smul]; rfl
    rw [← hr, hr_c, ← IsScalarTower.algebraMap_apply]

/-- If `ptH E A = 0` for short Weierstrass `E`, then `A` is a constant point from `E.Point`. -/
lemma const_of_ptH_eq_zero {Ω : Type*} [Field Ω] [IsAlgClosed Ω]
    (E : WeierstrassCurve.Affine Ω) [E.IsElliptic]
    (ha₁ : E.a₁ = 0) (ha₂ : E.a₂ = 0) (ha₃ : E.a₃ = 0)
    (A : (E.baseChange E.FunctionField).Point) (hA : ptH E A = 0) :
    ∃ C_pt : E.Point,
      A = Affine.Point.map (W' := E) (Algebra.ofId Ω E.FunctionField) C_pt := by
  cases A with
  | zero => exact ⟨0, (map_zero _).symm⟩
  | some xA yA hns =>
    have hpole0 : poleDeg E xA = 0 := by
      have h1 := ptH_coe E (Affine.Point.some xA yA hns)
      rw [hA] at h1
      exact h1.symm
    obtain ⟨c, rfl⟩ := eq_const_of_poleDeg_zero E hpole0
    have hEqA : yA ^ 2 = algebraMap Ω E.FunctionField (c ^ 3 + E.a₄ * c + E.a₆) := by
      have h := (Affine.equation_iff (algebraMap Ω E.FunctionField c) yA).mp hns.1
      have ha1K : (E.baseChange E.FunctionField).a₁ = 0 := by
        change algebraMap Ω E.FunctionField E.a₁ = 0; rw [ha₁, map_zero]
      have ha2K : (E.baseChange E.FunctionField).a₂ = 0 := by
        change algebraMap Ω E.FunctionField E.a₂ = 0; rw [ha₂, map_zero]
      have ha3K : (E.baseChange E.FunctionField).a₃ = 0 := by
        change algebraMap Ω E.FunctionField E.a₃ = 0; rw [ha₃, map_zero]
      rw [ha1K, ha2K, ha3K] at h
      simp only [zero_mul, add_zero, map_add, map_mul, map_pow] at h ⊢
      exact h
    have hdeg2 : (X ^ 2 - C (c ^ 3 + E.a₄ * c + E.a₆) : Polynomial Ω).degree ≠ 0 := by
      have hd : (X ^ 2 - C (c ^ 3 + E.a₄ * c + E.a₆) : Polynomial Ω).degree = 2 := by
        rw [degree_sub_eq_left_of_degree_lt]
        · rw [degree_X_pow]; rfl
        · exact lt_of_le_of_lt degree_C_le (by rw [degree_X_pow]; decide)
      rw [hd]; decide
    obtain ⟨d, hd⟩ := IsAlgClosed.exists_root (X ^ 2 - C (c ^ 3 + E.a₄ * c + E.a₆) : Polynomial Ω) hdeg2
    have hd_sq : d ^ 2 = c ^ 3 + E.a₄ * c + E.a₆ := by
      rw [IsRoot.def, eval_sub, eval_pow, eval_X, eval_C] at hd
      exact sub_eq_zero.mp hd
    have hy_or : yA = algebraMap Ω E.FunctionField d ∨ yA = algebraMap Ω E.FunctionField (-d) := by
      have hfac : (yA - algebraMap Ω E.FunctionField d) * (yA + algebraMap Ω E.FunctionField d) = 0 := by
        have h1 : (algebraMap Ω E.FunctionField d) ^ 2 =
            algebraMap Ω E.FunctionField (c ^ 3 + E.a₄ * c + E.a₆) := by rw [← map_pow, hd_sq]
        linear_combination hEqA - h1
      rcases mul_eq_zero.mp hfac with h1 | h2
      · exact Or.inl (sub_eq_zero.mp h1)
      · exact Or.inr (by rw [map_neg]; exact eq_neg_of_add_eq_zero_left h2)
    have hmake : ∀ d' : Ω, yA = algebraMap Ω E.FunctionField d' →
        ∃ C_pt : E.Point,
          Affine.Point.some (algebraMap Ω E.FunctionField c) yA hns =
            Affine.Point.map (W' := E) (Algebra.ofId Ω E.FunctionField) C_pt := by
      intro d' hd'
      subst hd'
      have hns_cd : E.Nonsingular c d' :=
        (E.baseChange_nonsingular (Algebra.ofId Ω E.FunctionField).injective c d').mp hns
      exact ⟨Affine.Point.some c d' hns_cd, rfl⟩
    rcases hy_or with hy | hy
    · exact hmake d hy
    · exact hmake (-d) hy

end ConstOfZeroHeight

section EvalAgreeAndCharPoly

variable {Ω : Type*} [Field Ω] [IsAlgClosed Ω]

/-- Rational function `u ∈ E.FunctionField` specializes to `c ∈ Ω` at `(x₀, y₀)`. -/
def SpecAt (E : WeierstrassCurve.Affine Ω) [E.IsElliptic] {x₀ y₀ : Ω} (h₀ : E.Equation x₀ y₀)
    (u : E.FunctionField) (c : Ω) : Prop :=
  ∃ n d : E.CoordinateRing,
    evalPoint E h₀ d ≠ 0 ∧
    u * algebraMap E.CoordinateRing E.FunctionField d =
      algebraMap E.CoordinateRing E.FunctionField n ∧
    evalPoint E h₀ n / evalPoint E h₀ d = c

lemma SpecAt_unique (E : WeierstrassCurve.Affine Ω) [E.IsElliptic] {x₀ y₀ : Ω} {h₀ : E.Equation x₀ y₀}
    {u : E.FunctionField} {c₁ c₂ : Ω}
    (h₁ : SpecAt E h₀ u c₁) (h₂ : SpecAt E h₀ u c₂) : c₁ = c₂ := by
  obtain ⟨n₁, d₁, hd₁, hu₁, he₁⟩ := h₁
  obtain ⟨n₂, d₂, hd₂, hu₂, he₂⟩ := h₂
  have hcross_K : algebraMap E.CoordinateRing E.FunctionField (n₁ * d₂) =
      algebraMap E.CoordinateRing E.FunctionField (n₂ * d₁) := by
    rw [map_mul, map_mul, ← hu₁, ← hu₂]; ring
  have hcross : n₁ * d₂ = n₂ * d₁ :=
    IsFractionRing.injective E.CoordinateRing E.FunctionField hcross_K
  have he := congrArg (evalPoint E h₀) hcross
  rw [map_mul, map_mul] at he
  rw [← he₁, ← he₂]
  exact (div_eq_div_iff hd₁ hd₂).mpr he

lemma SpecAt_const (E : WeierstrassCurve.Affine Ω) [E.IsElliptic] {x₀ y₀ : Ω} (h₀ : E.Equation x₀ y₀) (c : Ω) :
    SpecAt E h₀ (algebraMap Ω E.FunctionField c) c :=
  ⟨algebraMap Ω E.CoordinateRing c, 1, by simp, by
    rw [map_one, mul_one, ← IsScalarTower.algebraMap_apply], by
    simp⟩

lemma SpecAt_xK (E : WeierstrassCurve.Affine Ω) [E.IsElliptic] {x₀ y₀ : Ω} (h₀ : E.Equation x₀ y₀) :
    SpecAt E h₀ (xK E) x₀ :=
  ⟨xR E, 1, by simp, by rw [map_one, mul_one]; rfl, by rw [map_one, div_one]; exact evalPoint_X E h₀⟩

lemma SpecAt_yK (E : WeierstrassCurve.Affine Ω) [E.IsElliptic] {x₀ y₀ : Ω} (h₀ : E.Equation x₀ y₀) :
    SpecAt E h₀ (yK E) y₀ :=
  ⟨yR E, 1, by simp, by rw [map_one, mul_one]; rfl, by rw [map_one, div_one]; exact evalPoint_Y E h₀⟩

lemma SpecAt_add (E : WeierstrassCurve.Affine Ω) [E.IsElliptic] {x₀ y₀ : Ω} {h₀ : E.Equation x₀ y₀}
    {u₁ u₂ : E.FunctionField} {c₁ c₂ : Ω}
    (h₁ : SpecAt E h₀ u₁ c₁) (h₂ : SpecAt E h₀ u₂ c₂) :
    SpecAt E h₀ (u₁ + u₂) (c₁ + c₂) := by
  obtain ⟨n₁, d₁, hd₁, hu₁, he₁⟩ := h₁
  obtain ⟨n₂, d₂, hd₂, hu₂, he₂⟩ := h₂
  refine ⟨n₁ * d₂ + n₂ * d₁, d₁ * d₂, by rw [map_mul]; exact mul_ne_zero hd₁ hd₂, ?_, ?_⟩
  · rw [map_add, map_mul, map_mul, map_mul]
    calc (u₁ + u₂) * (algebraMap E.CoordinateRing E.FunctionField d₁ *
          algebraMap E.CoordinateRing E.FunctionField d₂)
        = (u₁ * algebraMap E.CoordinateRing E.FunctionField d₁) *
            algebraMap E.CoordinateRing E.FunctionField d₂ +
          (u₂ * algebraMap E.CoordinateRing E.FunctionField d₂) *
            algebraMap E.CoordinateRing E.FunctionField d₁ := by ring
      _ = _ := by rw [hu₁, hu₂]
  · rw [map_add, map_mul, map_mul, map_mul, ← he₁, ← he₂]
    field_simp [hd₁, hd₂]

lemma SpecAt_neg (E : WeierstrassCurve.Affine Ω) [E.IsElliptic] {x₀ y₀ : Ω} {h₀ : E.Equation x₀ y₀}
    {u : E.FunctionField} {c : Ω} (h : SpecAt E h₀ u c) :
    SpecAt E h₀ (-u) (-c) := by
  obtain ⟨n, d, hd, hu, he⟩ := h
  exact ⟨-n, d, hd, by rw [neg_mul, hu, map_neg], by rw [map_neg, neg_div, he]⟩

lemma SpecAt_sub (E : WeierstrassCurve.Affine Ω) [E.IsElliptic] {x₀ y₀ : Ω} {h₀ : E.Equation x₀ y₀}
    {u₁ u₂ : E.FunctionField} {c₁ c₂ : Ω}
    (h₁ : SpecAt E h₀ u₁ c₁) (h₂ : SpecAt E h₀ u₂ c₂) :
    SpecAt E h₀ (u₁ - u₂) (c₁ - c₂) := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact SpecAt_add E h₁ (SpecAt_neg E h₂)

lemma SpecAt_mul (E : WeierstrassCurve.Affine Ω) [E.IsElliptic] {x₀ y₀ : Ω} {h₀ : E.Equation x₀ y₀}
    {u₁ u₂ : E.FunctionField} {c₁ c₂ : Ω}
    (h₁ : SpecAt E h₀ u₁ c₁) (h₂ : SpecAt E h₀ u₂ c₂) :
    SpecAt E h₀ (u₁ * u₂) (c₁ * c₂) := by
  obtain ⟨n₁, d₁, hd₁, hu₁, he₁⟩ := h₁
  obtain ⟨n₂, d₂, hd₂, hu₂, he₂⟩ := h₂
  refine ⟨n₁ * n₂, d₁ * d₂, by rw [map_mul]; exact mul_ne_zero hd₁ hd₂, ?_, ?_⟩
  · rw [map_mul, map_mul]
    calc (u₁ * u₂) * (algebraMap E.CoordinateRing E.FunctionField d₁ *
          algebraMap E.CoordinateRing E.FunctionField d₂)
        = (u₁ * algebraMap E.CoordinateRing E.FunctionField d₁) *
          (u₂ * algebraMap E.CoordinateRing E.FunctionField d₂) := by ring
      _ = _ := by rw [hu₁, hu₂]
  · rw [map_mul, map_mul, ← he₁, ← he₂, div_mul_div_comm]

lemma SpecAt_pow (E : WeierstrassCurve.Affine Ω) [E.IsElliptic] {x₀ y₀ : Ω} {h₀ : E.Equation x₀ y₀}
    {u : E.FunctionField} {c : Ω} (h : SpecAt E h₀ u c) (m : ℕ) :
    SpecAt E h₀ (u ^ m) (c ^ m) := by
  induction m with
  | zero => simpa using SpecAt_const E h₀ 1
  | succ m ih => rw [pow_succ, pow_succ]; exact SpecAt_mul E ih h

lemma SpecAt_div (E : WeierstrassCurve.Affine Ω) [E.IsElliptic] {x₀ y₀ : Ω} {h₀ : E.Equation x₀ y₀}
    {u₁ u₂ : E.FunctionField} {c₁ c₂ : Ω}
    (h₁ : SpecAt E h₀ u₁ c₁) (h₂ : SpecAt E h₀ u₂ c₂) (hc₂ : c₂ ≠ 0) :
    SpecAt E h₀ (u₁ / u₂) (c₁ / c₂) := by
  obtain ⟨n₁, d₁, hd₁, hu₁, he₁⟩ := h₁
  obtain ⟨n₂, d₂, hd₂, hu₂, he₂⟩ := h₂
  have hn₂_eval : evalPoint E h₀ n₂ ≠ 0 := fun h0 ↦ hc₂ (by rw [← he₂, h0, zero_div])
  have hn₂_K : algebraMap E.CoordinateRing E.FunctionField n₂ ≠ 0 :=
    map_ne_zero_K E (fun h0 ↦ hn₂_eval (by rw [h0, map_zero]))
  have hu₂_ne : u₂ ≠ 0 := fun h0 ↦ hn₂_K (by rw [← hu₂, h0, zero_mul])
  refine ⟨n₁ * d₂, d₁ * n₂, by rw [map_mul]; exact mul_ne_zero hd₁ hn₂_eval, ?_, ?_⟩
  · rw [map_mul, map_mul]
    have hmul : u₂ * algebraMap E.CoordinateRing E.FunctionField d₂ =
        algebraMap E.CoordinateRing E.FunctionField n₂ := hu₂
    rw [div_eq_mul_inv]
    calc u₁ * u₂⁻¹ * (algebraMap E.CoordinateRing E.FunctionField d₁ *
            algebraMap E.CoordinateRing E.FunctionField n₂)
        = (u₁ * algebraMap E.CoordinateRing E.FunctionField d₁) *
          (u₂⁻¹ * (u₂ * algebraMap E.CoordinateRing E.FunctionField d₂)) := by rw [hmul]; ring
      _ = algebraMap E.CoordinateRing E.FunctionField n₁ *
          algebraMap E.CoordinateRing E.FunctionField d₂ := by
            rw [hu₁, inv_mul_cancel_left₀ hu₂_ne]
  · rw [map_mul, map_mul, ← he₁, ← he₂]
    field_simp [hd₁, hd₂, hn₂_eval]

lemma finite_zeros_of_coordRing (E : WeierstrassCurve.Affine Ω) [E.IsElliptic]
    {f : E.CoordinateRing} (hf : f ≠ 0) :
    {P₀ : E.Point | ∃ (x₀ y₀ : Ω) (h₀ : E.Nonsingular x₀ y₀),
      P₀ = Affine.Point.some x₀ y₀ h₀ ∧ evalPoint E h₀.1 f = 0}.Finite := by
  have _ : IsDedekindDomain E.CoordinateRing := isDedekindDomain_coordinateRing E
  let S := {P₀ : E.Point | ∃ (x₀ y₀ : Ω) (h₀ : E.Nonsingular x₀ y₀),
    P₀ = Affine.Point.some x₀ y₀ h₀ ∧ evalPoint E h₀.1 f = 0}
  let supp := Function.support (fun v : HeightOneSpectrum E.CoordinateRing ↦
    ordFin E v (algebraMap E.CoordinateRing E.FunctionField f))
  have hsupp_fin : supp.Finite := ordFin_algebraMap_support_finite E hf
  let toV : S → supp := fun P₀ ↦
    let x₀ := P₀.2.choose
    let y₀ := P₀.2.choose_spec.choose
    let h₀ := P₀.2.choose_spec.choose_spec.choose
    let hv : HeightOneSpectrum E.CoordinateRing :=
      { asIdeal := CoordinateRing.XYIdeal E x₀ (C y₀)
        isPrime := (XYIdeal_isMaximal E h₀.1).isPrime
        ne_bot := fun hbot ↦ by
          have hmem : CoordinateRing.XClass E x₀ ∈ (⊥ : Ideal E.CoordinateRing) := by
            rw [← hbot]; exact Ideal.subset_span (Set.mem_insert _ _)
          exact CoordinateRing.XClass_ne_zero x₀ (Ideal.mem_bot.mp hmem) }
    ⟨hv, by
      simp only [supp, Function.mem_support, ne_eq]
      have hmem : f ∈ hv.asIdeal := by
        change f ∈ CoordinateRing.XYIdeal E x₀ (C y₀)
        rw [← ker_evalPoint E h₀.1]
        exact P₀.2.choose_spec.choose_spec.choose_spec.2
      have hfK : algebraMap E.CoordinateRing E.FunctionField f ≠ 0 := map_ne_zero_K E hf
      have hlt : hv.valuation E.FunctionField (algebraMap E.CoordinateRing E.FunctionField f) < 1 :=
        (HeightOneSpectrum.valuation_lt_one_iff_mem hv f).mpr hmem
      have hvne : hv.valuation E.FunctionField (algebraMap E.CoordinateRing E.FunctionField f) ≠ 0 :=
        (Valuation.ne_zero_iff _).mpr hfK
      have hlog : (hv.valuation E.FunctionField (algebraMap E.CoordinateRing E.FunctionField f)).log < 0 := by
        rw [← WithZero.exp_log hvne] at hlt
        exact WithZero.exp_lt_exp.mp hlt
      unfold ordFin
      rw [if_neg hfK]; omega⟩
  have htoV_inj : Function.Injective toV := by
    intro a b hab
    apply Subtype.ext
    have hideal : CoordinateRing.XYIdeal E a.2.choose (C a.2.choose_spec.choose) =
        CoordinateRing.XYIdeal E b.2.choose (C b.2.choose_spec.choose) :=
      congrArg (fun x : supp ↦ x.1.asIdeal) hab
    have h1 := a.2.choose_spec.choose_spec.choose
    have h2 := b.2.choose_spec.choose_spec.choose
    obtain ⟨hx, hy⟩ := XYIdeal_injective E h1.1 h2.1 hideal
    rw [a.2.choose_spec.choose_spec.choose_spec.1, b.2.choose_spec.choose_spec.choose_spec.1]
    congr 1
  have _ : Finite supp := hsupp_fin.to_subtype
  exact Set.finite_coe_iff.mp (Finite.of_injective toV htoV_inj)

lemma finite_spec_zero_of_ne_zero (E : WeierstrassCurve.Affine Ω) [E.IsElliptic]
    {u : E.FunctionField} (hu : u ≠ 0) :
    {P₀ : E.Point | ∃ (x₀ y₀ : Ω) (h₀ : E.Nonsingular x₀ y₀),
      P₀ = Affine.Point.some x₀ y₀ h₀ ∧ SpecAt E h₀.1 u 0}.Finite := by
  obtain ⟨f, g, hg, rfl⟩ := IsFractionRing.div_surjective (A := E.CoordinateRing) u
  have hg' : g ≠ 0 := nonZeroDivisors.ne_zero hg
  have hf : f ≠ 0 := fun h0 ↦ hu (by simp [h0])
  refine (finite_zeros_of_coordRing E hf).subset ?_
  rintro P₀ ⟨x₀, y₀, h₀, rfl, n, d, hd, hnd, he0⟩
  refine ⟨x₀, y₀, h₀, rfl, ?_⟩
  have hn0 : evalPoint E h₀.1 n = 0 := (div_eq_zero_iff.mp he0).resolve_right hd
  have hcross_K : algebraMap E.CoordinateRing E.FunctionField (f * d) =
      algebraMap E.CoordinateRing E.FunctionField (n * g) := by
    rw [map_mul, map_mul, ← hnd]
    have hgK : algebraMap E.CoordinateRing E.FunctionField g ≠ 0 := map_ne_zero_K E hg'
    field_simp [hgK]
  have hcross : f * d = n * g :=
    IsFractionRing.injective E.CoordinateRing E.FunctionField hcross_K
  have he := congrArg (evalPoint E h₀.1) hcross
  rw [map_mul, map_mul, hn0, zero_mul] at he
  exact (mul_eq_zero.mp he).resolve_right hd

/-- Pointwise specialization predicate relating a generic point `A ∈ E(K)` to `Q₀ ∈ E(Ω)` at `P₀`. -/
def EvalPt (E : WeierstrassCurve.Affine Ω) [E.IsElliptic]
    (A : (E.baseChange E.FunctionField).Point) (P₀ Q₀ : E.Point) : Prop :=
  match P₀ with
  | .zero => False
  | .some _ _ h₀ =>
    match A, Q₀ with
    | .zero, .zero => True
    | .some xA yA _, .some xQ yQ _ => SpecAt E h₀.1 xA xQ ∧ SpecAt E h₀.1 yA yQ
    | _, _ => False

/-- `A ∈ E(K)` agrees with `α : E(Ω) → E(Ω)` outside a finite bad set `S`. -/
def EvalAgree (E : WeierstrassCurve.Affine Ω) [E.IsElliptic]
    (A : (E.baseChange E.FunctionField).Point) (α : E.Point → E.Point) : Prop :=
  ∃ S : Set E.Point, S.Finite ∧ ∀ P₀ : E.Point, P₀ ∉ S → EvalPt E A P₀ (α P₀)

lemma EvalAgree_zero (E : WeierstrassCurve.Affine Ω) [E.IsElliptic] :
    EvalAgree E 0 (fun _ ↦ 0) :=
  ⟨{0}, Set.finite_singleton 0, fun P₀ hP₀ ↦ by
    cases P₀ with
    | zero => exact absurd rfl hP₀
    | some x₀ y₀ h₀ => trivial⟩

lemma EvalAgree_generic (E : WeierstrassCurve.Affine Ω) [E.IsElliptic] :
    EvalAgree E (Affine.Point.some (xK E) (yK E) (generic_nonsingular_K E)) id :=
  ⟨{0}, Set.finite_singleton 0, fun P₀ hP₀ ↦ by
    cases P₀ with
    | zero => exact absurd rfl hP₀
    | some x₀ y₀ h₀ => exact ⟨SpecAt_xK E h₀.1, SpecAt_yK E h₀.1⟩⟩

lemma EvalAgree_neg (E : WeierstrassCurve.Affine Ω) [E.IsElliptic]
    {A : (E.baseChange E.FunctionField).Point} {α : E.Point → E.Point}
    (hA : EvalAgree E A α) :
    EvalAgree E (-A) (fun P₀ ↦ -(α P₀)) := by
  obtain ⟨S, hS, hSA⟩ := hA
  refine ⟨S, hS, fun P₀ hP₀ ↦ ?_⟩
  have hP := hSA P₀ hP₀
  cases P₀ with
  | zero => exact hP
  | some x₀ y₀ h₀ =>
    dsimp only
    cases A with
    | zero =>
      cases hα : α (Affine.Point.some x₀ y₀ h₀) with
      | zero =>
        change EvalPt E (-0) (Affine.Point.some x₀ y₀ h₀) (-0)
        rw [neg_zero, neg_zero]; trivial
      | some _ _ _ => rw [hα] at hP; exact hP.elim
    | some xA yA hnsA =>
      cases hα : α (Affine.Point.some x₀ y₀ h₀) with
      | zero => rw [hα] at hP; exact hP.elim
      | some xQ yQ hnsQ =>
        rw [hα] at hP
        change EvalPt E (-(Affine.Point.some xA yA hnsA)) (Affine.Point.some x₀ y₀ h₀)
          (-(Affine.Point.some xQ yQ hnsQ))
        rw [Affine.Point.neg_some, Affine.Point.neg_some]
        refine ⟨hP.1, ?_⟩
        unfold Affine.negY
        exact SpecAt_sub E (SpecAt_sub E (SpecAt_neg E hP.2)
          (SpecAt_mul E (SpecAt_const E h₀.1 E.a₁) hP.1)) (SpecAt_const E h₀.1 E.a₃)

lemma EvalAgree_add (E : WeierstrassCurve.Affine Ω) [E.IsElliptic]
    {A B : (E.baseChange E.FunctionField).Point} {α β : E.Point → E.Point}
    (hA : EvalAgree E A α) (hB : EvalAgree E B β) :
    EvalAgree E (A + B) (fun P₀ ↦ α P₀ + β P₀) := by
  obtain ⟨SA, hSA, hEA⟩ := hA
  obtain ⟨SB, hSB, hEB⟩ := hB
  cases A with
  | zero =>
    refine ⟨SA ∪ SB, hSA.union hSB, fun P₀ hP₀ ↦ ?_⟩
    have hPA := hEA P₀ (fun h ↦ hP₀ (Or.inl h))
    have hPB := hEB P₀ (fun h ↦ hP₀ (Or.inr h))
    cases P₀ with
    | zero => exact hPA
    | some x₀ y₀ h₀ =>
      dsimp only
      cases hα : α (Affine.Point.some x₀ y₀ h₀) with
      | zero =>
        change EvalPt E (0 + B) (Affine.Point.some x₀ y₀ h₀) (0 + β (Affine.Point.some x₀ y₀ h₀))
        rw [zero_add, zero_add]; exact hPB
      | some _ _ _ => rw [hα] at hPA; exact hPA.elim
  | some x₁ y₁ h₁ =>
    cases B with
    | zero =>
      refine ⟨SA ∪ SB, hSA.union hSB, fun P₀ hP₀ ↦ ?_⟩
      have hPA := hEA P₀ (fun h ↦ hP₀ (Or.inl h))
      have hPB := hEB P₀ (fun h ↦ hP₀ (Or.inr h))
      cases P₀ with
      | zero => exact hPB
      | some x₀ y₀ h₀ =>
        dsimp only
        cases hβ : β (Affine.Point.some x₀ y₀ h₀) with
        | zero =>
          change EvalPt E (Affine.Point.some x₁ y₁ h₁ + 0) (Affine.Point.some x₀ y₀ h₀)
            (α (Affine.Point.some x₀ y₀ h₀) + 0)
          rw [add_zero, add_zero]; exact hPA
        | some _ _ _ => rw [hβ] at hPB; exact hPB.elim
    | some x₂ y₂ h₂ =>
      let Wk := E.baseChange E.FunctionField
      by_cases hx12 : x₁ = x₂
      · by_cases hy12 : y₁ = Wk.negY x₂ y₂
        · -- `A + B = 0`!
          have hAB0 : Affine.Point.some x₁ y₁ h₁ + Affine.Point.some x₂ y₂ h₂ = 0 :=
            Affine.Point.add_of_Y_eq hx12 hy12
          rw [hAB0]
          refine ⟨SA ∪ SB, hSA.union hSB, fun P₀ hP₀ ↦ ?_⟩
          have hPA := hEA P₀ (fun h ↦ hP₀ (Or.inl h))
          have hPB := hEB P₀ (fun h ↦ hP₀ (Or.inr h))
          cases P₀ with
          | zero => exact hPA
          | some x₀ y₀ h₀ =>
            dsimp only
            cases hα : α (Affine.Point.some x₀ y₀ h₀) with
            | zero => rw [hα] at hPA; exact hPA.elim
            | some xα yα hnsα =>
              cases hβ : β (Affine.Point.some x₀ y₀ h₀) with
              | zero => rw [hβ] at hPB; exact hPB.elim
              | some xβ yβ hnsβ =>
                rw [hα] at hPA; rw [hβ] at hPB
                have hxab : xα = xβ := SpecAt_unique E hPA.1 (hx12 ▸ hPB.1)
                have hneg_spec : SpecAt E h₀.1 (Wk.negY x₂ y₂) (E.negY xβ yβ) := by
                  unfold Affine.negY
                  exact SpecAt_sub E (SpecAt_sub E (SpecAt_neg E hPB.2)
                    (SpecAt_mul E (SpecAt_const E h₀.1 E.a₁) hPB.1)) (SpecAt_const E h₀.1 E.a₃)
                have hyab : yα = E.negY xβ yβ := SpecAt_unique E hPA.2 (hy12 ▸ hneg_spec)
                rw [Affine.Point.add_of_Y_eq hxab hyab]; trivial
        · -- Doubling case: `x₁ = x₂`, `y₁ ≠ negY x₂ y₂`, so `y₁ - negY x₁ y₁ ≠ 0`!
          have hy1_eq_y2 : y₁ = y₂ := by
            have heq1 := (Affine.equation_iff x₁ y₁).mp h₁.1
            have heq2 := (Affine.equation_iff x₂ y₂).mp h₂.1
            rw [hx12] at heq1
            have hfac : (y₁ - y₂) * (y₁ - Wk.negY x₂ y₂) = 0 := by
              unfold Affine.negY; linear_combination heq1 - heq2
            exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right (sub_ne_zero.mpr hy12))
          have hden_ne : y₁ - Wk.negY x₂ y₂ ≠ 0 := sub_ne_zero.mpr hy12
          let S_den := {P₀ : E.Point | ∃ (x₀ y₀ : Ω) (h₀ : E.Nonsingular x₀ y₀),
            P₀ = Affine.Point.some x₀ y₀ h₀ ∧ SpecAt E h₀.1 (y₁ - Wk.negY x₂ y₂) 0}
          have hS_den : S_den.Finite := finite_spec_zero_of_ne_zero E hden_ne
          refine ⟨SA ∪ SB ∪ S_den, (hSA.union hSB).union hS_den, fun P₀ hP₀ ↦ ?_⟩
          have hPA := hEA P₀ (fun h ↦ hP₀ (Or.inl (Or.inl h)))
          have hPB := hEB P₀ (fun h ↦ hP₀ (Or.inl (Or.inr h)))
          have hPden : P₀ ∉ S_den := fun h ↦ hP₀ (Or.inr h)
          cases P₀ with
          | zero => exact hPA
          | some x₀ y₀ h₀ =>
            dsimp only
            cases hα : α (Affine.Point.some x₀ y₀ h₀) with
            | zero => rw [hα] at hPA; exact hPA.elim
            | some xα yα hnsα =>
              cases hβ : β (Affine.Point.some x₀ y₀ h₀) with
              | zero => rw [hβ] at hPB; exact hPB.elim
              | some xβ yβ hnsβ =>
                rw [hα] at hPA; rw [hβ] at hPB
                have hxab : xα = xβ := SpecAt_unique E hPA.1 (hx12 ▸ hPB.1)
                have hneg_spec : SpecAt E h₀.1 (Wk.negY x₂ y₂) (E.negY xβ yβ) := by
                  unfold Affine.negY
                  exact SpecAt_sub E (SpecAt_sub E (SpecAt_neg E hPB.2)
                    (SpecAt_mul E (SpecAt_const E h₀.1 E.a₁) hPB.1)) (SpecAt_const E h₀.1 E.a₃)
                have hden_spec : SpecAt E h₀.1 (y₁ - Wk.negY x₂ y₂) (yα - E.negY xβ yβ) :=
                  SpecAt_sub E hPA.2 hneg_spec
                have hyab_ne : yα ≠ E.negY xβ yβ := by
                  intro h; apply hPden
                  refine ⟨x₀, y₀, h₀, rfl, ?_⟩
                  rwa [sub_eq_zero.mpr h] at hden_spec
                have hnot_neg_K : ¬(x₁ = x₂ ∧ y₁ = Wk.negY x₂ y₂) := fun ⟨_, h⟩ ↦ hy12 h
                have hnot_neg_Ω : ¬(xα = xβ ∧ yα = E.negY xβ yβ) := fun ⟨_, h⟩ ↦ hyab_ne h
                rw [Affine.Point.add_some hnot_neg_K, Affine.Point.add_some hnot_neg_Ω]
                have hsl_spec : SpecAt E h₀.1 (Wk.slope x₁ x₂ y₁ y₂) (E.slope xα xβ yα yβ) := by
                  rw [Affine.slope_of_Y_ne hx12 hy12, Affine.slope_of_Y_ne hxab hyab_ne]
                  have hnum : SpecAt E h₀.1
                      (3 * x₁ ^ 2 + 2 * Wk.a₂ * x₁ + Wk.a₄ - Wk.a₁ * y₁)
                      (3 * xα ^ 2 + 2 * E.a₂ * xα + E.a₄ - E.a₁ * yα) :=
                    SpecAt_sub E
                      (SpecAt_add E
                        (SpecAt_add E
                          (SpecAt_mul E (by simpa only [map_ofNat] using SpecAt_const E h₀.1 3) (SpecAt_pow E hPA.1 2))
                          (SpecAt_mul E (SpecAt_mul E (by simpa only [map_ofNat] using SpecAt_const E h₀.1 2) (SpecAt_const E h₀.1 E.a₂)) hPA.1))
                        (SpecAt_const E h₀.1 E.a₄))
                      (SpecAt_mul E (SpecAt_const E h₀.1 E.a₁) hPA.2)
                  have hden' : SpecAt E h₀.1 (y₁ - Wk.negY x₁ y₁) (yα - E.negY xα yα) := by
                    have hyab : yα = yβ := SpecAt_unique E hPA.2 (hy1_eq_y2 ▸ hPB.2)
                    rw [hx12, hy1_eq_y2, hxab, hyab]
                    simpa [hy1_eq_y2, hyab] using hden_spec
                  have hden_ne_Ω : yα - E.negY xα yα ≠ 0 := by
                    have hyab : yα = yβ := SpecAt_unique E hPA.2 (hy1_eq_y2 ▸ hPB.2)
                    rw [hxab, hyab]; exact sub_ne_zero.mpr (by rwa [hyab] at hyab_ne)
                  exact SpecAt_div E hnum hden' hden_ne_Ω
                have hx3 : SpecAt E h₀.1 (Wk.addX x₁ x₂ (Wk.slope x₁ x₂ y₁ y₂))
                    (E.addX xα xβ (E.slope xα xβ yα yβ)) := by
                  unfold Affine.addX
                  exact SpecAt_sub E (SpecAt_sub E (SpecAt_sub E
                    (SpecAt_add E (SpecAt_pow E hsl_spec 2)
                      (SpecAt_mul E (SpecAt_const E h₀.1 E.a₁) hsl_spec))
                    (SpecAt_const E h₀.1 E.a₂)) hPA.1) hPB.1
                refine ⟨hx3, ?_⟩
                unfold Affine.addY Affine.negAddY Affine.negY
                exact SpecAt_sub E (SpecAt_sub E (SpecAt_neg E
                  (SpecAt_add E (SpecAt_mul E hsl_spec (SpecAt_sub E hx3 hPA.1)) hPA.2))
                  (SpecAt_mul E (SpecAt_const E h₀.1 E.a₁) hx3)) (SpecAt_const E h₀.1 E.a₃)
      · -- Chord case: `x₁ ≠ x₂`, so `x₁ - x₂ ≠ 0`!
        have hden_ne : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx12
        let S_den := {P₀ : E.Point | ∃ (x₀ y₀ : Ω) (h₀ : E.Nonsingular x₀ y₀),
          P₀ = Affine.Point.some x₀ y₀ h₀ ∧ SpecAt E h₀.1 (x₁ - x₂) 0}
        have hS_den : S_den.Finite := finite_spec_zero_of_ne_zero E hden_ne
        refine ⟨SA ∪ SB ∪ S_den, (hSA.union hSB).union hS_den, fun P₀ hP₀ ↦ ?_⟩
        have hPA := hEA P₀ (fun h ↦ hP₀ (Or.inl (Or.inl h)))
        have hPB := hEB P₀ (fun h ↦ hP₀ (Or.inl (Or.inr h)))
        have hPden : P₀ ∉ S_den := fun h ↦ hP₀ (Or.inr h)
        cases P₀ with
        | zero => exact hPA
        | some x₀ y₀ h₀ =>
          dsimp only
          cases hα : α (Affine.Point.some x₀ y₀ h₀) with
          | zero => rw [hα] at hPA; exact hPA.elim
          | some xα yα hnsα =>
            cases hβ : β (Affine.Point.some x₀ y₀ h₀) with
            | zero => rw [hβ] at hPB; exact hPB.elim
            | some xβ yβ hnsβ =>
              rw [hα] at hPA; rw [hβ] at hPB
              have hden_spec : SpecAt E h₀.1 (x₁ - x₂) (xα - xβ) := SpecAt_sub E hPA.1 hPB.1
              have hxab_ne : xα ≠ xβ := by
                intro h; apply hPden
                refine ⟨x₀, y₀, h₀, rfl, ?_⟩
                rwa [sub_eq_zero.mpr h] at hden_spec
              have hnot_neg_K : ¬(x₁ = x₂ ∧ y₁ = Wk.negY x₂ y₂) := fun ⟨h, _⟩ ↦ hx12 h
              have hnot_neg_Ω : ¬(xα = xβ ∧ yα = E.negY xβ yβ) := fun ⟨h, _⟩ ↦ hxab_ne h
              rw [Affine.Point.add_some hnot_neg_K, Affine.Point.add_some hnot_neg_Ω]
              have hsl_spec : SpecAt E h₀.1 (Wk.slope x₁ x₂ y₁ y₂) (E.slope xα xβ yα yβ) := by
                rw [Affine.slope_of_X_ne hx12, Affine.slope_of_X_ne hxab_ne]
                exact SpecAt_div E (SpecAt_sub E hPA.2 hPB.2) hden_spec (sub_ne_zero.mpr hxab_ne)
              have hx3 : SpecAt E h₀.1 (Wk.addX x₁ x₂ (Wk.slope x₁ x₂ y₁ y₂))
                  (E.addX xα xβ (E.slope xα xβ yα yβ)) := by
                unfold Affine.addX
                exact SpecAt_sub E (SpecAt_sub E (SpecAt_sub E
                  (SpecAt_add E (SpecAt_pow E hsl_spec 2)
                    (SpecAt_mul E (SpecAt_const E h₀.1 E.a₁) hsl_spec))
                  (SpecAt_const E h₀.1 E.a₂)) hPA.1) hPB.1
              refine ⟨hx3, ?_⟩
              unfold Affine.addY Affine.negAddY Affine.negY
              exact SpecAt_sub E (SpecAt_sub E (SpecAt_neg E
                (SpecAt_add E (SpecAt_mul E hsl_spec (SpecAt_sub E hx3 hPA.1)) hPA.2))
                (SpecAt_mul E (SpecAt_const E h₀.1 E.a₁) hx3)) (SpecAt_const E h₀.1 E.a₃)

lemma EvalAgree_sub (E : WeierstrassCurve.Affine Ω) [E.IsElliptic]
    {A B : (E.baseChange E.FunctionField).Point} {α β : E.Point → E.Point}
    (hA : EvalAgree E A α) (hB : EvalAgree E B β) :
    EvalAgree E (A - B) (fun P₀ ↦ α P₀ - β P₀) := by
  simpa only [sub_eq_add_neg] using EvalAgree_add E hA (EvalAgree_neg E hB)

lemma EvalAgree_zsmul (E : WeierstrassCurve.Affine Ω) [E.IsElliptic]
    {A : (E.baseChange E.FunctionField).Point} {α : E.Point → E.Point}
    (hA : EvalAgree E A α) (n : ℤ) :
    EvalAgree E (n • A) (fun P₀ ↦ n • α P₀) := by
  have hnat : ∀ m : ℕ, EvalAgree E (m • A) (fun P₀ ↦ m • α P₀) := by
    intro m
    induction m with
    | zero => simpa only [zero_nsmul] using EvalAgree_zero E
    | succ m ih =>
      simpa only [succ_nsmul] using EvalAgree_add E ih hA
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · simpa only [natCast_zsmul] using hnat m
  · simpa only [neg_smul, natCast_zsmul] using EvalAgree_neg E (hnat m)

private lemma infinite_of_isAlgClosed (K : Type*) [Field K] [IsAlgClosed K] : Infinite K := by
  by_contra hnot
  have hfin : Finite K := not_infinite_iff_finite.mp hnot
  let _ : Fintype K := Fintype.ofFinite K
  let P : Polynomial K := (∏ a : K, (X - C a)) + 1
  have hmonic : (∏ a : K, (X - C a : Polynomial K)).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun a _ ↦ Polynomial.monic_X_sub_C a
  have hdeg_prod : (∏ a : K, (X - C a : Polynomial K)).degree = (Fintype.card K : ℕ) := by
    rw [Polynomial.degree_prod_of_monic _ _ (fun a _ ↦ Polynomial.monic_X_sub_C a)]
    simp [Polynomial.degree_X_sub_C]
  have hcard_pos : 1 < Fintype.card K := Fintype.one_lt_card
  have hdeg_P : P.degree ≠ 0 := by
    have hdeg1 : (1 : Polynomial K).degree < (∏ a : K, (X - C a : Polynomial K)).degree := by
      rw [Polynomial.degree_one, hdeg_prod]
      have h0lt : (0 : ℕ) < Fintype.card K := by omega
      exact WithBot.coe_lt_coe.mpr h0lt
    rw [show P.degree = (∏ a : K, (X - C a : Polynomial K)).degree from
      Polynomial.degree_add_eq_left_of_degree_lt hdeg1, hdeg_prod]
    intro h0
    have h0' : Fintype.card K = 0 := WithBot.coe_eq_coe.mp h0
    omega
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_root P hdeg_P
  rw [IsRoot.def, eval_add, eval_one, eval_prod] at hr
  have hprod0 : ∏ a : K, (X - C a).eval r = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ r) (by simp)
  rw [hprod0, zero_add] at hr
  exact one_ne_zero hr

private lemma infinite_point_of_algClosed (E : WeierstrassCurve.Affine Ω) [E.IsElliptic]
    (ha₁ : E.a₁ = 0) (ha₂ : E.a₂ = 0) (ha₃ : E.a₃ = 0) :
    Infinite E.Point := by
  have _ : Infinite Ω := infinite_of_isAlgClosed Ω
  let f : Ω → E.Point := fun x ↦
    have hdeg : (X ^ 2 - C (x ^ 3 + E.a₄ * x + E.a₆) : Polynomial Ω).degree ≠ 0 := by
      have hd : (X ^ 2 - C (x ^ 3 + E.a₄ * x + E.a₆) : Polynomial Ω).degree = 2 := by
        rw [degree_sub_eq_left_of_degree_lt]
        · rw [degree_X_pow]; rfl
        · exact lt_of_le_of_lt degree_C_le (by rw [degree_X_pow]; decide)
      rw [hd]; decide
    let y := (IsAlgClosed.exists_root (X ^ 2 - C (x ^ 3 + E.a₄ * x + E.a₆) : Polynomial Ω) hdeg).choose
    have hy : y ^ 2 = x ^ 3 + E.a₄ * x + E.a₆ := by
      have hr := (IsAlgClosed.exists_root (X ^ 2 - C (x ^ 3 + E.a₄ * x + E.a₆) : Polynomial Ω) hdeg).choose_spec
      rw [IsRoot.def, eval_sub, eval_pow, eval_X, eval_C] at hr
      exact sub_eq_zero.mp hr
    have hEq : E.Equation x y := by rw [Affine.equation_iff, ha₁, ha₂, ha₃]; simpa using hy
    Affine.Point.some x y ((Affine.equation_iff_nonsingular_of_Δ_ne_zero E.isUnit_Δ.ne_zero).mp hEq)
  have hf : Function.Injective f := by
    intro x₁ x₂ h
    dsimp only [f] at h
    injection h
  exact Infinite.of_injective f hf

/-- Main Theorem of Section 4: Characteristic polynomial of Frobenius on `W(AlgebraicClosure (ZMod p))`
    for any short Weierstrass elliptic curve `W` over `ZMod p` (`p` odd prime). -/
theorem frob_charpoly {p : ℕ} [hpFact : Fact p.Prime] (hp2 : p ≠ 2)
    (W : WeierstrassCurve (ZMod p)) [W.IsElliptic]
    (ha₁ : W.a₁ = 0) (ha₂ : W.a₂ = 0) (ha₃ : W.a₃ = 0) :
    ∀ P₀ : (W.toAffine.baseChange (AlgebraicClosure (ZMod p))).Point,
      frobPtHom W (frobPtHom W P₀) -
        ((p : ℤ) + 1 - (Nat.card W.toAffine.Point : ℤ)) • frobPtHom W P₀ +
        (p : ℤ) • P₀ = 0 := by
  have hp : p.Prime := hpFact.out
  let Ωp := AlgebraicClosure (ZMod p)
  let E : WeierstrassCurve.Affine Ωp := W.toAffine.baseChange Ωp
  have _ : E.IsElliptic := baseChange_isElliptic_algClosure W
  have hEa₁ : E.a₁ = 0 := by change algebraMap (ZMod p) Ωp W.a₁ = 0; rw [ha₁, map_zero]
  have hEa₂ : E.a₂ = 0 := by change algebraMap (ZMod p) Ωp W.a₂ = 0; rw [ha₂, map_zero]
  have hEa₃ : E.a₃ = 0 := by change algebraMap (ZMod p) Ωp W.a₃ = 0; rw [ha₃, map_zero]
  set N₁ : ℤ := (Nat.card W.toAffine.Point : ℤ)
  set a_p : ℤ := (p : ℤ) + 1 - N₁
  let P : (E.baseChange E.FunctionField).Point :=
    Affine.Point.some (xK E) (yK E) (generic_nonsingular_K E)
  let Q : (E.baseChange E.FunctionField).Point :=
    Affine.Point.some (xK E ^ (p ^ 1)) (yK E ^ (p ^ 1)) (generic_frob_eq W 1).2
  let R : (E.baseChange E.FunctionField).Point :=
    Affine.Point.some (xK E ^ (p ^ 2)) (yK E ^ (p ^ 2)) (generic_frob_eq W 2).2
  have hP_ht : ptH E P = 2 := by
    have h := ptH_generic_pow E 1 le_rfl (by simpa only [pow_one] using generic_nonsingular_K E)
    simpa only [pow_one, mul_one] using h
  have hQ_ht : ptH E Q = 2 * p :=
    (ptH_generic_pow E (p ^ 1) (by simpa using hp.one_le) (generic_frob_eq W 1).2).trans (by simp)
  have hR_ht : ptH E R = 2 * p ^ 2 :=
    ptH_generic_pow E (p ^ 2) (by nlinarith [hp.one_le]) (generic_frob_eq W 2).2
  have hQP_ht : (ptH E (Q - P) : ℤ) = 2 * N₁ := by
    have h1 := (ptH_frob_sub_generic_eq W (k := 1) le_rfl).2
    have h2 : Nat.card {P₀ : E.Point // (frobPtHom W)^[1] P₀ = P₀} = Nat.card W.toAffine.Point :=
      card_fix1_eq W
    rw [h1, h2]; push_cast; rfl
  have hRQ_ht : (ptH E (R - Q) : ℤ) = 2 * (p : ℤ) * N₁ := by
    have h1 := ptH_frob_R_sub_Q W
    have h1z : (ptH E (R - Q) : ℤ) = (p : ℤ) * (ptH E (Q - P) : ℤ) := by exact_mod_cast h1
    rw [h1z, hQP_ht]; ring
  have hRP_ht : (ptH E (R - P) : ℤ) = 2 * ((p : ℤ) + 1 - a_p) * ((p : ℤ) + 1 + a_p) := by
    have h1 := (ptH_frob_sub_generic_eq W (k := 2) (by norm_num)).2
    have h2 := card_fix2_eq hp2 W ha₁ ha₂ ha₃
    have h1z : (ptH E (R - P) : ℤ) =
        2 * (Nat.card {P₀ : E.Point // (frobPtHom W)^[2] P₀ = P₀} : ℤ) := by exact_mod_cast h1
    rw [h1z, h2]; ring
  have h0 : ptH E 0 = 0 := by unfold ptH; rw [ptHInt_zero]; rfl
  have hneg : ∀ X : (E.baseChange E.FunctionField).Point, ptH E (-X) = ptH E X := fun X ↦ by
    unfold ptH; rw [ptHInt_neg]
  set A : (E.baseChange E.FunctionField).Point := (p : ℤ) • P + (-a_p) • Q + (1 : ℤ) • R
  have hA_ht : ptH E A = 0 := by
    have hq := quad_form_three (ptH E) h0 hneg (ptH_parallelogram E) P Q R (p : ℤ) (-a_p) 1
    rw [hP_ht, hQ_ht, hR_ht, hQP_ht, hRP_ht, hRQ_ht] at hq
    have hq0 : (ptH E A : ℤ) = 0 := by
      dsimp only [A]
      rw [hq]
      have hN₁ : N₁ = (p : ℤ) + 1 - a_p := by dsimp only [a_p]; ring
      rw [hN₁]; push_cast; ring
    exact_mod_cast hq0
  have hA_eq : A = R - a_p • Q + (p : ℤ) • P := by
    dsimp only [A]; rw [one_zsmul, neg_smul]; abel
  -- `A` is a constant point `C_pt : E.Point`!
  obtain ⟨C_pt, hC_pt⟩ := const_of_ptH_eq_zero E hEa₁ hEa₂ hEa₃ A hA_ht
  -- `A` agrees with the endomorphism `α : P₀ ↦ π(π P₀) - a_p • π P₀ + p • P₀` outside a finite set `S`!
  let α : E.Point →+ E.Point :=
    (frobPtHom W).comp (frobPtHom W) - a_p • frobPtHom W + (p : ℤ) • AddMonoidHom.id _
  have hEval_P : EvalAgree E P id := EvalAgree_generic E
  have hEval_Q : EvalAgree E Q (frobPtHom W) :=
    ⟨{0}, Set.finite_singleton 0, fun P₀ hP₀ ↦ by
      cases P₀ with
      | zero => exact absurd rfl hP₀
      | some x₀ y₀ h₀ =>
        rw [frobPtHom_some]
        refine ⟨by simpa only [pow_one] using SpecAt_pow E (SpecAt_xK E h₀.1) p,
          by simpa only [pow_one] using SpecAt_pow E (SpecAt_yK E h₀.1) p⟩⟩
  have hEval_R : EvalAgree E R (fun P₀ ↦ frobPtHom W (frobPtHom W P₀)) :=
    ⟨{0}, Set.finite_singleton 0, fun P₀ hP₀ ↦ by
      cases P₀ with
      | zero => exact absurd rfl hP₀
      | some x₀ y₀ h₀ =>
        obtain ⟨h', hh'⟩ := frob_iter_some W 2 h₀
        change EvalPt E R (Affine.Point.some x₀ y₀ h₀) ((frobPtHom W)^[2] (Affine.Point.some x₀ y₀ h₀))
        rw [hh']
        exact ⟨SpecAt_pow E (SpecAt_xK E h₀.1) (p ^ 2), SpecAt_pow E (SpecAt_yK E h₀.1) (p ^ 2)⟩⟩
  have hEval_A : EvalAgree E A α := by
    rw [hA_eq]
    exact EvalAgree_add E (EvalAgree_sub E hEval_R (EvalAgree_zsmul E hEval_Q a_p))
      (EvalAgree_zsmul E hEval_P (p : ℤ))
  obtain ⟨S, hS_fin, hSA⟩ := hEval_A
  have hα_const : ∀ P₀ : E.Point, P₀ ∉ S → α P₀ = C_pt := by
    intro P₀ hP₀
    have hpt := hSA P₀ hP₀
    rw [hC_pt] at hpt
    cases P₀ with
    | zero => exact hpt.elim
    | some x₀ y₀ h₀ =>
      cases C_pt with
      | zero =>
        change EvalPt E (Affine.Point.map (W' := E) (Algebra.ofId Ωp E.FunctionField) 0) _ _ at hpt
        rw [map_zero] at hpt
        cases hα : α (Affine.Point.some x₀ y₀ h₀) with
        | zero => rfl
        | some _ _ _ => rw [hα] at hpt; exact hpt.elim
      | some c d hcd =>
        cases hα : α (Affine.Point.some x₀ y₀ h₀) with
        | zero => rw [hα] at hpt; exact hpt.elim
        | some xα yα hnsα =>
          rw [hα] at hpt
          have hx : xα = c := SpecAt_unique E hpt.1 (SpecAt_const E h₀.1 c)
          have hy : yα = d := SpecAt_unique E hpt.2 (SpecAt_const E h₀.1 d)
          subst hx; subst hy; rfl
  -- Since `E.Point` is infinite and `α` is an `AddMonoidHom`, `C_pt = 0` and `α = 0` everywhere!
  have _ : Infinite E.Point := infinite_point_of_algClosed E hEa₁ hEa₂ hEa₃
  have hC0 : C_pt = 0 := by
    obtain ⟨P₁, hP₁⟩ := (Set.Infinite.nonempty (Set.infinite_univ.sdiff hS_fin))
    let S₁ : Set E.Point := S ∪ (fun x ↦ x - P₁) '' S
    have hS₁ : S₁.Finite := hS_fin.union (hS_fin.image _)
    obtain ⟨P₂, hP₂⟩ := (Set.Infinite.nonempty (Set.infinite_univ.sdiff hS₁))
    have hP₂_notS : P₂ ∉ S := fun h ↦ hP₂.2 (Or.inl h)
    have hP₁₂_notS : P₁ + P₂ ∉ S := fun h ↦ hP₂.2 (Or.inr ⟨P₁ + P₂, h, add_sub_cancel_left P₁ P₂⟩)
    have h1 := hα_const P₁ hP₁.2
    have h2 := hα_const P₂ hP₂_notS
    have h12 := hα_const (P₁ + P₂) hP₁₂_notS
    rw [map_add, h1, h2] at h12
    have h0' : C_pt + C_pt = 0 + C_pt := by rw [zero_add]; exact h12
    exact add_right_cancel h0'
  intro P₀
  let S₀ : Set E.Point := S ∪ (fun x ↦ x - P₀) '' S
  have hS₀ : S₀.Finite := hS_fin.union (hS_fin.image _)
  obtain ⟨P₁, hP₁⟩ := (Set.Infinite.nonempty (Set.infinite_univ.sdiff hS₀))
  have hP₁_notS : P₁ ∉ S := fun h ↦ hP₁.2 (Or.inl h)
  have hP₀₁_notS : P₀ + P₁ ∉ S := fun h ↦ hP₁.2 (Or.inr ⟨P₀ + P₁, h, add_sub_cancel_left P₀ P₁⟩)
  have h1 := hα_const P₁ hP₁_notS
  have h01 := hα_const (P₀ + P₁) hP₀₁_notS
  rw [hC0] at h1 h01
  have hα0 : α P₀ = 0 := by
    rw [map_add, h1, add_zero] at h01
    exact h01
  exact hα0

end EvalAgreeAndCharPoly

end

end Mod5Sec4

-- ============================================================================
-- Section 5: Final assembly of the mod-5 congruence theorem
-- ============================================================================

namespace Mod5Final

open WeierstrassCurve Mod5Sec1 Mod5Sec23 Mod5Sec3 Mod5Sec3b Mod5Sec4
open scoped Classical

private lemma ratModP_add {p : ℕ} [Fact p.Prime] {a b : ℚ}
    (ha : ¬ p ∣ a.den) (hb : ¬ p ∣ b.den) :
    ratModP p (a + b) = ratModP p a + ratModP p b := by
  have hden_ne : ∀ q : ℚ, ¬ p ∣ q.den → (q.den : ZMod p) ≠ 0 := fun q hq h0 ↦
    hq ((ZMod.natCast_eq_zero_iff _ _).mp h0)
  have hab_den : ¬ p ∣ (a + b).den := by
    intro hdvd
    have hle : (a + b).den ∣ a.den * b.den := Rat.add_den_dvd a b
    have hmul : p ∣ a.den * b.den := hdvd.trans hle
    exact ((Fact.out : p.Prime).dvd_mul.mp hmul).elim ha hb
  have hnum_eq : ((a + b).num : ℤ) * (a.den : ℤ) * (b.den : ℤ) =
      (a.num * (b.den : ℤ) + b.num * (a.den : ℤ)) * ((a + b).den : ℤ) := by
    have hq : (a + b) * ((a + b).den : ℚ) * (a.den : ℚ) * (b.den : ℚ) =
        (a * (a.den : ℚ) * (b.den : ℚ) + b * (b.den : ℚ) * (a.den : ℚ)) * ((a + b).den : ℚ) := by ring
    rw [Rat.mul_den_eq_num, Rat.mul_den_eq_num, Rat.mul_den_eq_num] at hq
    exact_mod_cast hq
  have hz := congrArg (Int.cast (R := ZMod p)) hnum_eq
  simp only [Int.cast_mul, Int.cast_add, Int.cast_natCast] at hz
  have h1 := hden_ne a ha
  have h2 := hden_ne b hb
  have h3 := hden_ne (a + b) hab_den
  unfold ratModP
  field_simp [h1, h2, h3]
  linear_combination hz

private lemma ratModP_neg {p : ℕ} [Fact p.Prime] (a : ℚ) :
    ratModP p (-a) = -ratModP p a := by
  unfold ratModP; simp

private lemma ratModP_sub {p : ℕ} [Fact p.Prime] {a b : ℚ}
    (ha : ¬ p ∣ a.den) (hb : ¬ p ∣ b.den) :
    ratModP p (a - b) = ratModP p a - ratModP p b := by
  rw [sub_eq_add_neg, ratModP_add ha (by simpa using hb), ratModP_neg, ← sub_eq_add_neg]

private lemma ratModP_mul {p : ℕ} [Fact p.Prime] {a b : ℚ}
    (ha : ¬ p ∣ a.den) (hb : ¬ p ∣ b.den) :
    ratModP p (a * b) = ratModP p a * ratModP p b := by
  have hden_ne : ∀ q : ℚ, ¬ p ∣ q.den → (q.den : ZMod p) ≠ 0 := fun q hq h0 ↦
    hq ((ZMod.natCast_eq_zero_iff _ _).mp h0)
  have hab_den : ¬ p ∣ (a * b).den := by
    intro hdvd
    have hle : (a * b).den ∣ a.den * b.den := Rat.mul_den_dvd a b
    have hmul : p ∣ a.den * b.den := hdvd.trans hle
    exact ((Fact.out : p.Prime).dvd_mul.mp hmul).elim ha hb
  have hnum_eq : ((a * b).num : ℤ) * (a.den : ℤ) * (b.den : ℤ) =
      (a.num * b.num) * ((a * b).den : ℤ) := by
    have hq : (a * b) * ((a * b).den : ℚ) * (a.den : ℚ) * (b.den : ℚ) =
        ((a * (a.den : ℚ)) * (b * (b.den : ℚ))) * ((a * b).den : ℚ) := by ring
    rw [Rat.mul_den_eq_num, Rat.mul_den_eq_num, Rat.mul_den_eq_num] at hq
    exact_mod_cast hq
  have hz := congrArg (Int.cast (R := ZMod p)) hnum_eq
  simp only [Int.cast_mul, Int.cast_natCast] at hz
  have h1 := hden_ne a ha
  have h2 := hden_ne b hb
  have h3 := hden_ne (a * b) hab_den
  unfold ratModP
  field_simp [h1, h2, h3]
  linear_combination hz

private lemma ratModP_natCast {p : ℕ} [Fact p.Prime] (n : ℕ) :
    ratModP p (n : ℚ) = (n : ZMod p) := by
  unfold ratModP; simp

private lemma not_dvd_add_den {p : ℕ} (hp : p.Prime) {a b : ℚ}
    (ha : ¬ p ∣ a.den) (hb : ¬ p ∣ b.den) : ¬ p ∣ (a + b).den := fun h ↦
  (hp.dvd_mul.mp (h.trans (Rat.add_den_dvd a b))).elim ha hb

private lemma not_dvd_mul_den {p : ℕ} (hp : p.Prime) {a b : ℚ}
    (ha : ¬ p ∣ a.den) (hb : ¬ p ∣ b.den) : ¬ p ∣ (a * b).den := fun h ↦
  (hp.dvd_mul.mp (h.trans (Rat.mul_den_dvd a b))).elim ha hb

private lemma not_dvd_sub_den {p : ℕ} (hp : p.Prime) {a b : ℚ}
    (ha : ¬ p ∣ a.den) (hb : ¬ p ∣ b.den) : ¬ p ∣ (a - b).den := by
  rw [sub_eq_add_neg]; exact not_dvd_add_den hp ha (by simpa using hb)

private lemma not_dvd_pow_den {p : ℕ} (hp : p.Prime) {a : ℚ}
    (ha : ¬ p ∣ a.den) (n : ℕ) : ¬ p ∣ (a ^ n).den := by
  induction n with
  | zero => simp [hp.not_dvd_one]
  | succ n ih => rw [pow_succ]; exact not_dvd_mul_den hp ih ha

private lemma not_dvd_nat_den {p : ℕ} (hp : p.Prime) (n : ℕ) : ¬ p ∣ (n : ℚ).den := by
  simp [hp.not_dvd_one]

private lemma card_point_variableChange {F : Type*} [Field F] (C : VariableChange F)
    (W : WeierstrassCurve.Affine F) [W.IsElliptic] :
    Nat.card (C • W).Point = Nat.card W.Point :=
  (Nat.card_congr (pointEquivOfVariableChange C W).toEquiv).symm

/-- Reducing `toShortWeierstrass E` modulo a good prime `p` gives a variable change of
    `reduceCurveModP E p`, hence the same number of `ZMod p`-points! -/
private lemma card_reduceCurveModP_short (E : WeierstrassCurve.Affine ℚ)
    {p : ℕ} [hpFact : Fact p.Prime] (hp2 : p ≠ 2) (hp3 : p ≠ 3)
    (ha₁ : ¬ p ∣ E.a₁.den) (ha₂ : ¬ p ∣ E.a₂.den) (ha₃ : ¬ p ∣ E.a₃.den)
    (ha₄ : ¬ p ∣ E.a₄.den) (ha₆ : ¬ p ∣ E.a₆.den)
    [(reduceCurveModP (E : WeierstrassCurve ℚ) p).IsElliptic] :
    Nat.card (reduceCurveModP (toShortWeierstrass E : WeierstrassCurve ℚ) p).toAffine.Point =
      Nat.card (reduceCurveModP (E : WeierstrassCurve ℚ) p).toAffine.Point := by
  have hp : p.Prime := hpFact.out
  let C : VariableChange ℚ := shortVarChange E
  have h2d : ¬ p ∣ (2 : ℚ).den := by simpa using not_dvd_nat_den hp 2
  have h3d : ¬ p ∣ (3 : ℚ).den := by simpa using not_dvd_nat_den hp 3
  have h4d : ¬ p ∣ (4 : ℚ).den := by simpa using not_dvd_nat_den hp 4
  have hrat2 : ratModP p (2 : ℚ) = 2 := by simpa using ratModP_natCast (p := p) 2
  have hrat3 : ratModP p (3 : ℚ) = 3 := by simpa using ratModP_natCast (p := p) 3
  have h2_ndvd : ¬ p ∣ (2 : ℚ)⁻¹.den := by
    have : ((2 : ℚ)⁻¹).den = 2 := by norm_num
    rw [this]; intro h; exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
  have h3_ndvd : ¬ p ∣ (3 : ℚ)⁻¹.den := by
    have : ((3 : ℚ)⁻¹).den = 3 := by norm_num
    rw [this]; intro h; exact hp3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h)
  have h12_ndvd : ¬ p ∣ (12 : ℚ)⁻¹.den := by
    have : ((12 : ℚ)⁻¹).den = 12 := by norm_num
    rw [this]; intro h
    have h12 : p ∣ 2 * (2 * 3) := by simpa using h
    rcases hp.dvd_mul.mp h12 with h2 | h6
    · exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2)
    · rcases hp.dvd_mul.mp h6 with h2 | h3
      · exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2)
      · exact hp3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h3)
  have hb2_den : ¬ p ∣ E.b₂.den := by
    unfold WeierstrassCurve.b₂
    exact not_dvd_add_den hp (not_dvd_pow_den hp ha₁ 2) (not_dvd_mul_den hp h4d ha₂)
  have hCr_den : ¬ p ∣ C.r.den := by
    dsimp only [C, shortVarChange]
    rw [div_eq_mul_inv]
    exact not_dvd_mul_den hp (by simpa using hb2_den) h12_ndvd
  have hCs_den : ¬ p ∣ C.s.den := by
    dsimp only [C, shortVarChange]
    rw [div_eq_mul_inv]
    exact not_dvd_mul_den hp (by simpa using ha₁) h2_ndvd
  have hCt_den : ¬ p ∣ C.t.den := by
    dsimp only [C, shortVarChange]
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact not_dvd_mul_den hp
      (by
        rw [Rat.neg_den]
        exact not_dvd_sub_den hp ha₃
          (not_dvd_mul_den hp (not_dvd_mul_den hp hb2_den ha₁) h12_ndvd))
      h2_ndvd
  have hCu : (C.u : ℚ) = 1 := rfl
  let Cp : VariableChange (ZMod p) := ⟨1, ratModP p C.r, ratModP p C.s, ratModP p C.t⟩
  have hpow : ∀ (a : ℚ) (n : ℕ), ¬ p ∣ a.den → ratModP p (a ^ n) = (ratModP p a) ^ n := by
    intro a n ha
    induction n with
    | zero => simp [ratModP]
    | succ n ih => rw [pow_succ, pow_succ, ratModP_mul (not_dvd_pow_den hp ha n) ha, ih]
  have hcurve_eq : reduceCurveModP (toShortWeierstrass E : WeierstrassCurve ℚ) p =
      Cp • reduceCurveModP (E : WeierstrassCurve ℚ) p := by
    have ha1_eq : (reduceCurveModP (toShortWeierstrass E : WeierstrassCurve ℚ) p).a₁ =
        (Cp • reduceCurveModP (E : WeierstrassCurve ℚ) p).a₁ := by
      change ratModP p (C • (E : WeierstrassCurve ℚ)).a₁ = _
      rw [WeierstrassCurve.variableChange_a₁, WeierstrassCurve.variableChange_a₁]
      simp only [Units.val_inv_eq_inv_val, hCu, inv_one, one_mul, Cp, Units.val_one]
      rw [ratModP_add ha₁ (not_dvd_mul_den hp h2d hCs_den),
        ratModP_mul h2d hCs_den, hrat2]
      rfl
    have ha2_eq : (reduceCurveModP (toShortWeierstrass E : WeierstrassCurve ℚ) p).a₂ =
        (Cp • reduceCurveModP (E : WeierstrassCurve ℚ) p).a₂ := by
      change ratModP p (C • (E : WeierstrassCurve ℚ)).a₂ = _
      rw [WeierstrassCurve.variableChange_a₂, WeierstrassCurve.variableChange_a₂]
      simp only [Units.val_inv_eq_inv_val, hCu, inv_one, one_pow, one_mul, Cp, Units.val_one]
      rw [ratModP_sub
            (not_dvd_add_den hp (not_dvd_sub_den hp ha₂ (not_dvd_mul_den hp hCs_den ha₁))
              (not_dvd_mul_den hp h3d hCr_den))
            (not_dvd_pow_den hp hCs_den 2),
          ratModP_add (not_dvd_sub_den hp ha₂ (not_dvd_mul_den hp hCs_den ha₁))
            (not_dvd_mul_den hp h3d hCr_den),
          ratModP_sub ha₂ (not_dvd_mul_den hp hCs_den ha₁),
          ratModP_mul hCs_den ha₁, ratModP_mul h3d hCr_den,
          hrat3, hpow C.s 2 hCs_den]
      rfl
    have ha3_eq : (reduceCurveModP (toShortWeierstrass E : WeierstrassCurve ℚ) p).a₃ =
        (Cp • reduceCurveModP (E : WeierstrassCurve ℚ) p).a₃ := by
      change ratModP p (C • (E : WeierstrassCurve ℚ)).a₃ = _
      rw [WeierstrassCurve.variableChange_a₃, WeierstrassCurve.variableChange_a₃]
      simp only [Units.val_inv_eq_inv_val, hCu, inv_one, one_pow, one_mul, Cp, Units.val_one]
      rw [ratModP_add
            (not_dvd_add_den hp ha₃ (not_dvd_mul_den hp hCr_den ha₁))
            (not_dvd_mul_den hp h2d hCt_den),
          ratModP_add ha₃ (not_dvd_mul_den hp hCr_den ha₁),
          ratModP_mul hCr_den ha₁, ratModP_mul h2d hCt_den, hrat2]
      rfl
    have ha4_eq : (reduceCurveModP (toShortWeierstrass E : WeierstrassCurve ℚ) p).a₄ =
        (Cp • reduceCurveModP (E : WeierstrassCurve ℚ) p).a₄ := by
      change ratModP p (C • (E : WeierstrassCurve ℚ)).a₄ = _
      rw [WeierstrassCurve.variableChange_a₄, WeierstrassCurve.variableChange_a₄]
      simp only [Units.val_inv_eq_inv_val, hCu, inv_one, one_pow, one_mul, Cp, Units.val_one]
      have hd1 := not_dvd_mul_den hp hCs_den ha₃
      have hd2 := not_dvd_mul_den hp (not_dvd_mul_den hp h2d hCr_den) ha₂
      have hd3 := not_dvd_mul_den hp (not_dvd_add_den hp hCt_den (not_dvd_mul_den hp hCr_den hCs_den)) ha₁
      have hd4 := not_dvd_mul_den hp h3d (not_dvd_pow_den hp hCr_den 2)
      have hd5 := not_dvd_mul_den hp (not_dvd_mul_den hp h2d hCs_den) hCt_den
      rw [ratModP_sub (not_dvd_add_den hp (not_dvd_sub_den hp (not_dvd_add_den hp (not_dvd_sub_den hp ha₄ hd1) hd2) hd3) hd4) hd5,
          ratModP_add (not_dvd_sub_den hp (not_dvd_add_den hp (not_dvd_sub_den hp ha₄ hd1) hd2) hd3) hd4,
          ratModP_sub (not_dvd_add_den hp (not_dvd_sub_den hp ha₄ hd1) hd2) hd3,
          ratModP_add (not_dvd_sub_den hp ha₄ hd1) hd2,
          ratModP_sub ha₄ hd1,
          ratModP_mul hCs_den ha₃,
          ratModP_mul (not_dvd_mul_den hp h2d hCr_den) ha₂,
          ratModP_mul h2d hCr_den,
          ratModP_mul (not_dvd_add_den hp hCt_den (not_dvd_mul_den hp hCr_den hCs_den)) ha₁,
          ratModP_add hCt_den (not_dvd_mul_den hp hCr_den hCs_den),
          ratModP_mul hCr_den hCs_den,
          ratModP_mul h3d (not_dvd_pow_den hp hCr_den 2),
          hpow C.r 2 hCr_den,
          ratModP_mul (not_dvd_mul_den hp h2d hCs_den) hCt_den,
          ratModP_mul h2d hCs_den,
          hrat2, hrat3]
      rfl
    have ha6_eq : (reduceCurveModP (toShortWeierstrass E : WeierstrassCurve ℚ) p).a₆ =
        (Cp • reduceCurveModP (E : WeierstrassCurve ℚ) p).a₆ := by
      change ratModP p (C • (E : WeierstrassCurve ℚ)).a₆ = _
      rw [WeierstrassCurve.variableChange_a₆, WeierstrassCurve.variableChange_a₆]
      simp only [Units.val_inv_eq_inv_val, hCu, inv_one, one_pow, one_mul, Cp, Units.val_one]
      have hd1 := not_dvd_mul_den hp hCr_den ha₄
      have hd2 := not_dvd_mul_den hp (not_dvd_pow_den hp hCr_den 2) ha₂
      have hd3 := not_dvd_pow_den hp hCr_den 3
      have hd4 := not_dvd_mul_den hp hCt_den ha₃
      have hd5 := not_dvd_pow_den hp hCt_den 2
      have hd6 := not_dvd_mul_den hp (not_dvd_mul_den hp hCr_den hCt_den) ha₁
      rw [ratModP_sub (not_dvd_sub_den hp (not_dvd_sub_den hp (not_dvd_add_den hp (not_dvd_add_den hp (not_dvd_add_den hp ha₆ hd1) hd2) hd3) hd4) hd5) hd6,
          ratModP_sub (not_dvd_sub_den hp (not_dvd_add_den hp (not_dvd_add_den hp (not_dvd_add_den hp ha₆ hd1) hd2) hd3) hd4) hd5,
          ratModP_sub (not_dvd_add_den hp (not_dvd_add_den hp (not_dvd_add_den hp ha₆ hd1) hd2) hd3) hd4,
          ratModP_add (not_dvd_add_den hp (not_dvd_add_den hp ha₆ hd1) hd2) hd3,
          ratModP_add (not_dvd_add_den hp ha₆ hd1) hd2,
          ratModP_add ha₆ hd1,
          ratModP_mul hCr_den ha₄,
          ratModP_mul (not_dvd_pow_den hp hCr_den 2) ha₂, hpow C.r 2 hCr_den,
          hpow C.r 3 hCr_den,
          ratModP_mul hCt_den ha₃, hpow C.t 2 hCt_den,
          ratModP_mul (not_dvd_mul_den hp hCr_den hCt_den) ha₁, ratModP_mul hCr_den hCt_den]
      rfl
    cases h1 : reduceCurveModP (toShortWeierstrass E : WeierstrassCurve ℚ) p
    cases h2 : Cp • reduceCurveModP (E : WeierstrassCurve ℚ) p
    rw [h1, h2] at ha1_eq ha2_eq ha3_eq ha4_eq ha6_eq
    dsimp only at ha1_eq ha2_eq ha3_eq ha4_eq ha6_eq
    subst ha1_eq; subst ha2_eq; subst ha3_eq; subst ha4_eq; subst ha6_eq
    rfl
  rw [hcurve_eq]
  exact card_point_variableChange Cp (reduceCurveModP (E : WeierstrassCurve ℚ) p).toAffine

/-- Restrict an equivariant `AddEquiv` on `galoisRepresentation.V` to 5-torsion. -/
private noncomputable def restrictFiveTorsion {E₁ E₂ : WeierstrassCurve.Affine ℚ}
    (e : E₁.galoisRepresentation.V ≃+ E₂.galoisRepresentation.V) :
    (nsmulAddMonoidHom (α := E₁.galoisRepresentation.V) 5).ker ≃+
    (nsmulAddMonoidHom (α := E₂.galoisRepresentation.V) 5).ker where
  toFun x := ⟨e x.1, by
    change 5 • e x.1 = 0
    rw [← map_nsmul]; have hx : 5 • x.1 = 0 := x.2; rw [hx, map_zero]⟩
  invFun y := ⟨e.symm y.1, by
    change 5 • e.symm y.1 = 0
    rw [← map_nsmul]; have hy : 5 • y.1 = 0 := y.2; rw [hy, map_zero]⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.1)
  right_inv y := Subtype.ext (e.apply_symm_apply y.1)
  map_add' x y := Subtype.ext (map_add e x.1 y.1)

/-- If `z ≠ 0`, `5 • z = 0`, and `d • z = 0` in an additive group, then `5 ∣ d`. -/
private lemma five_dvd_of_zsmul_eq_zero {G : Type*} [AddCommGroup G]
    {z : G} (hz0 : z ≠ 0) (hz5 : 5 • z = 0) {d : ℤ} (hdz : d • z = 0) :
    (5 : ℤ) ∣ d := by
  by_contra hndvd
  have h5prime : Prime (5 : ℤ) := Nat.prime_iff_prime_int.mp Nat.prime_five
  have hcop : IsCoprime (5 : ℤ) d := h5prime.coprime_iff_not_dvd.mpr hndvd
  obtain ⟨u, v, huv⟩ := hcop
  have hz5' : (5 : ℤ) • z = 0 := by
    rw [show (5 : ℤ) = ((5 : ℕ) : ℤ) from rfl, natCast_zsmul]
    exact hz5
  have hz_zero : z = 0 := by
    calc z = (1 : ℤ) • z := (one_zsmul z).symm
      _ = (u * 5 + v * d) • z := by rw [huv]
      _ = u • ((5 : ℤ) • z) + v • (d • z) := by rw [add_zsmul, mul_zsmul, mul_zsmul]
      _ = 0 := by rw [hz5', hdz, smul_zero, smul_zero, add_zero]
  exact hz0 hz_zero

theorem main_H2 : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R3_H3_R1.H2 := by
  intro E E' _ _ ⟨e, he⟩
  let S : WeierstrassCurve.Affine ℚ := toShortWeierstrass E
  let S' : WeierstrassCurve.Affine ℚ := toShortWeierstrass E'
  have _ : S.IsElliptic := by
    change (toShortWeierstrass E : WeierstrassCurve ℚ).IsElliptic
    rw [WeierstrassCurve.isElliptic_iff, toShortWeierstrass_Δ]
    exact E.isUnit_Δ
  have _ : S'.IsElliptic := by
    change (toShortWeierstrass E' : WeierstrassCurve ℚ).IsElliptic
    rw [WeierstrassCurve.isElliptic_iff, toShortWeierstrass_Δ]
    exact E'.isUnit_Δ
  obtain ⟨eSE, heSE⟩ := toShortWeierstrass_galoisEquiv E
  obtain ⟨eSE', heSE'⟩ := toShortWeierstrass_galoisEquiv E'
  let eS : (nsmulAddMonoidHom (α := S.galoisRepresentation.V) 5).ker ≃+
           (nsmulAddMonoidHom (α := S'.galoisRepresentation.V) 5).ker :=
    ((restrictFiveTorsion eSE).symm.trans e).trans (restrictFiveTorsion eSE')
  have heS : ∀ (σ : Field.absoluteGaloisGroup ℚ)
      (x y : (nsmulAddMonoidHom (α := S.galoisRepresentation.V) 5).ker),
      (y : S.galoisRepresentation.V) = S.galoisRepresentation.ρ σ x →
      (eS y : S'.galoisRepresentation.V) = S'.galoisRepresentation.ρ σ (eS x) := by
    intro σ x y hxy
    let xE : (nsmulAddMonoidHom (α := E.galoisRepresentation.V) 5).ker :=
      (restrictFiveTorsion eSE).symm x
    let yE : (nsmulAddMonoidHom (α := E.galoisRepresentation.V) 5).ker :=
      (restrictFiveTorsion eSE).symm y
    have hxyE : (yE : E.galoisRepresentation.V) = E.galoisRepresentation.ρ σ xE := by
      apply eSE.injective
      have h1 : eSE (eSE.symm (y.1 : (S.baseChange (AlgebraicClosure ℚ)).Point)) = y.1 :=
        eSE.apply_symm_apply _
      have h2 := heSE σ (eSE.symm (x.1 : (S.baseChange (AlgebraicClosure ℚ)).Point))
      have h3 : eSE (eSE.symm (x.1 : (S.baseChange (AlgebraicClosure ℚ)).Point)) = x.1 :=
        eSE.apply_symm_apply _
      change eSE (eSE.symm (y.1 : (S.baseChange (AlgebraicClosure ℚ)).Point)) =
        eSE (Affine.Point.map _ (eSE.symm (x.1 : (S.baseChange (AlgebraicClosure ℚ)).Point)))
      rw [h1, h2, h3]
      exact hxy
    have hxyE' : (e yE : E'.galoisRepresentation.V) = E'.galoisRepresentation.ρ σ (e xE) :=
      he σ xE yE hxyE
    have h4 := heSE' σ ((e xE).1 : (E'.baseChange (AlgebraicClosure ℚ)).Point)
    change eSE' ((e yE).1 : (E'.baseChange (AlgebraicClosure ℚ)).Point) =
      Affine.Point.map _ (eSE' ((e xE).1 : (E'.baseChange (AlgebraicClosure ℚ)).Point))
    rw [← h4]
    exact congrArg eSE' hxyE'
  -- Conductor-like modulus `M` divisible by `30` and all bad primes of `E, E', S, S'`.
  let badCurve (W : WeierstrassCurve ℚ) : ℕ :=
    W.a₁.den * W.a₂.den * W.a₃.den * W.a₄.den * W.a₆.den * W.Δ.num.natAbs * W.Δ.den
  have hbad_pos : ∀ (W : WeierstrassCurve.Affine ℚ) [W.IsElliptic], 0 < badCurve W := by
    intro W _
    have hΔ0 : W.Δ ≠ 0 := W.isUnit_Δ.ne_zero
    have hnum : 0 < W.Δ.num.natAbs := Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr hΔ0)
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos
      W.a₁.den_pos W.a₂.den_pos) W.a₃.den_pos) W.a₄.den_pos) W.a₆.den_pos) hnum) W.Δ.den_pos
  let B : ℕ := badCurve E * badCurve E' * badCurve S * badCurve S'
  let M : ℕ := 30 * B
  have hM_ge : 2 ≤ M := by
    have hprod : 1 ≤ B :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (hbad_pos E) (hbad_pos E')) (hbad_pos S)) (hbad_pos S')
    dsimp only [M]; omega
  refine ⟨M, by omega, LFunction_congr_mod5_of_good_primes E E' hM_ge ?_⟩
  intro p hp hpM
  have _ : Fact p.Prime := ⟨hp⟩
  have hndvd_M : ∀ d : ℕ, d ∣ M → ¬ p ∣ d := fun d hd hpd ↦ hpM (hpd.trans hd)
  have h30_dvd : 30 ∣ M := dvd_mul_right 30 B
  have hB_dvd : B ∣ M := dvd_mul_left B 30
  have hp2 : p ≠ 2 := fun h ↦ hndvd_M 2 (dvd_trans (by decide) h30_dvd) (by rw [h])
  have hp3 : p ≠ 3 := fun h ↦ hndvd_M 3 (dvd_trans (by decide) h30_dvd) (by rw [h])
  have hp5 : p ≠ 5 := fun h ↦ hndvd_M 5 (dvd_trans (by decide) h30_dvd) (by rw [h])
  have hbadE : ¬ p ∣ badCurve E := hndvd_M _ (dvd_trans
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _) hB_dvd)
  have hbadE' : ¬ p ∣ badCurve E' := hndvd_M _ (dvd_trans
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _) hB_dvd)
  have hbadS : ¬ p ∣ badCurve S := hndvd_M _ (dvd_trans
    (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) hB_dvd)
  have hbadS' : ¬ p ∣ badCurve S' := hndvd_M _ (dvd_trans (dvd_mul_left _ _) hB_dvd)
  have hsplit : ∀ (W : WeierstrassCurve ℚ), ¬ p ∣ badCurve W →
      ¬ p ∣ W.a₁.den ∧ ¬ p ∣ W.a₂.den ∧ ¬ p ∣ W.a₃.den ∧ ¬ p ∣ W.a₄.den ∧ ¬ p ∣ W.a₆.den ∧
      ¬ p ∣ W.Δ.num.natAbs ∧ ¬ p ∣ W.Δ.den := by
    intro W hW
    dsimp only [badCurve] at hW
    refine ⟨fun h ↦ hW (h.trans (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _) _) _) _)),
      fun h ↦ hW (h.trans (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _) _) _) _)),
      fun h ↦ hW (h.trans (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _) _) _)),
      fun h ↦ hW (h.trans (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _) _)),
      fun h ↦ hW (h.trans (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _)),
      fun h ↦ hW (h.trans (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)),
      fun h ↦ hW (h.trans (dvd_mul_left _ _))⟩
  obtain ⟨hE1, hE2, hE3, hE4, hE6, hEΔn, hEΔd⟩ := hsplit E hbadE
  obtain ⟨hE'1, hE'2, hE'3, hE'4, hE'6, hE'Δn, hE'Δd⟩ := hsplit E' hbadE'
  obtain ⟨hS1, hS2, hS3, hS4, hS6, hSΔn, hSΔd⟩ := hsplit S hbadS
  obtain ⟨hS'1, hS'2, hS'3, hS'4, hS'6, hS'Δn, hS'Δd⟩ := hsplit S' hbadS'
  obtain ⟨hE_ell_p, hE_L1, hE_Lp, hE_rec⟩ := LFunction_good_prime E hp hp2 hp3 hE1 hE2 hE3 hE4 hE6 hEΔn hEΔd
  obtain ⟨hE'_ell_p, hE'_L1, hE'_Lp, hE'_rec⟩ := LFunction_good_prime E' hp hp2 hp3 hE'1 hE'2 hE'3 hE'4 hE'6 hE'Δn hE'Δd
  obtain ⟨hS_ell_p, _, _, _⟩ := LFunction_good_prime S hp hp2 hp3 hS1 hS2 hS3 hS4 hS6 hSΔn hSΔd
  obtain ⟨hS'_ell_p, _, _, _⟩ := LFunction_good_prime S' hp hp2 hp3 hS'1 hS'2 hS'3 hS'4 hS'6 hS'Δn hS'Δd
  have _ : (reduceCurveModP (E : WeierstrassCurve ℚ) p).IsElliptic := hE_ell_p
  have _ : (reduceCurveModP (E' : WeierstrassCurve ℚ) p).IsElliptic := hE'_ell_p
  have _ : (reduceCurveModP (S : WeierstrassCurve ℚ) p).IsElliptic := hS_ell_p
  have _ : (reduceCurveModP (S' : WeierstrassCurve ℚ) p).IsElliptic := hS'_ell_p
  refine ⟨⟨hE_L1, hE'_L1⟩, ?_, hE_rec, hE'_rec⟩
  -- Compare `a_p(S)` and `a_p(S')` modulo 5 via `torsion_frob_transfer` + `frob_charpoly`!
  obtain ⟨y₀, y₀', hy₀'_ne, hy₀'_5, htransfer⟩ :=
    torsion_frob_transfer S S' (toShortWeierstrass_a₁ E) (toShortWeierstrass_a₂ E)
      (toShortWeierstrass_a₃ E) (toShortWeierstrass_a₁ E') (toShortWeierstrass_a₂ E')
      (toShortWeierstrass_a₃ E') eS heS hp2 hp5 hS4 hS6 hS'4 hS'6 hS_ell_p hS'_ell_p
  have hred0 : ratModP p 0 = 0 := by simp [ratModP]
  have hSp_a₁ : (reduceCurveModP (S : WeierstrassCurve ℚ) p).a₁ = 0 := by
    change ratModP p S.a₁ = 0; rw [toShortWeierstrass_a₁ E, hred0]
  have hSp_a₂ : (reduceCurveModP (S : WeierstrassCurve ℚ) p).a₂ = 0 := by
    change ratModP p S.a₂ = 0; rw [toShortWeierstrass_a₂ E, hred0]
  have hSp_a₃ : (reduceCurveModP (S : WeierstrassCurve ℚ) p).a₃ = 0 := by
    change ratModP p S.a₃ = 0; rw [toShortWeierstrass_a₃ E, hred0]
  have hS'p_a₁ : (reduceCurveModP (S' : WeierstrassCurve ℚ) p).a₁ = 0 := by
    change ratModP p S'.a₁ = 0; rw [toShortWeierstrass_a₁ E', hred0]
  have hS'p_a₂ : (reduceCurveModP (S' : WeierstrassCurve ℚ) p).a₂ = 0 := by
    change ratModP p S'.a₂ = 0; rw [toShortWeierstrass_a₂ E', hred0]
  have hS'p_a₃ : (reduceCurveModP (S' : WeierstrassCurve ℚ) p).a₃ = 0 := by
    change ratModP p S'.a₃ = 0; rw [toShortWeierstrass_a₃ E', hred0]
  have hcharS := frob_charpoly hp2 (reduceCurveModP (S : WeierstrassCurve ℚ) p) hSp_a₁ hSp_a₂ hSp_a₃ y₀
  have hcharS_tr := htransfer ((p : ℤ) + 1 - (Nat.card (reduceCurveModP (S : WeierstrassCurve ℚ) p).toAffine.Point : ℤ)) hcharS
  have hcharS' := frob_charpoly hp2 (reduceCurveModP (S' : WeierstrassCurve ℚ) p) hS'p_a₁ hS'p_a₂ hS'p_a₃ y₀'
  set aS : ℤ := (p : ℤ) + 1 - (Nat.card (reduceCurveModP (S : WeierstrassCurve ℚ) p).toAffine.Point : ℤ)
  set aS' : ℤ := (p : ℤ) + 1 - (Nat.card (reduceCurveModP (S' : WeierstrassCurve ℚ) p).toAffine.Point : ℤ)
  set z := frobPtHom (reduceCurveModP (S' : WeierstrassCurve ℚ) p) y₀'
  have hz_ne : z ≠ 0 := fun h0 ↦ hy₀'_ne (frobPtHom_injective _ (h0.trans (map_zero _).symm))
  have hz_5 : 5 • z = 0 := by
    dsimp only [z]; rw [← map_nsmul, hy₀'_5, map_zero]
  have hdiff_z : (aS' - aS) • z = 0 := by
    have hsub : (frobPtHom _ (frobPtHom _ y₀') - aS • z + (p : ℤ) • y₀') -
        (frobPtHom _ (frobPtHom _ y₀') - aS' • z + (p : ℤ) • y₀') = 0 := by
      rw [hcharS_tr, hcharS', sub_self]
    have hrearr : (aS' - aS) • z =
        (frobPtHom _ (frobPtHom _ y₀') - aS • z + (p : ℤ) • y₀') -
        (frobPtHom _ (frobPtHom _ y₀') - aS' • z + (p : ℤ) • y₀') := by
      rw [sub_zsmul]; abel_nf
    rw [hrearr, hsub]
  have h5_dvd : (5 : ℤ) ∣ aS' - aS := five_dvd_of_zsmul_eq_zero hz_ne hz_5 hdiff_z
  have hcardE := card_reduceCurveModP_short E hp2 hp3 hE1 hE2 hE3 hE4 hE6
  have hcardE' := card_reduceCurveModP_short E' hp2 hp3 hE'1 hE'2 hE'3 hE'4 hE'6
  rw [hE'_Lp, hE_Lp, ← hcardE', ← hcardE]
  exact h5_dvd

end Mod5Final


theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R3_H3_R1.H2 :=
  Mod5Final.main_H2
