import OMAStatements.S_mo_486978
import Mathlib

open OMA.S_mo_486978 Complex ComplexConjugate

-- Answer: yes (using a discontinuous additive map, i.e. the axiom of choice).
-- Let `ℓ : ℝ → ℚ` be `ℚ`-linear with `ℓ 1 = 1` and `ℓ π = 0`, and let `ψ x = x + ℓ x * π`.
-- `ψ` is an additive bijection of `ℝ` fixing `2π`, so it induces an automorphism of the angle
-- group. Put `f z = ‖z‖ e^{i ψ(arg z)}`; `f` is a bijection of `ℂ` that is multiplicative,
-- real-homogeneous and commutes with complex conjugation. Transporting the addition of `ℂ`
-- along `f` gives `u ⊕ v = f⁻¹ (f u + f v)`, a vector space structure with the standard real
-- scalar multiplication, equivariant under every rotation `z ↦ a z` and every reflection
-- `z ↦ a z̄` (these are all the real linear isometries of `ℂ`). It differs from `+`, since
-- `f (e^{i}) + f (e^{-i}) = 2 cos (1 + π) ≠ 2 cos 1 = f (e^{i} + e^{-i})`.

namespace OMA.P_mo_486978

/-- The map `z ↦ ‖z‖ e^{i ψ(arg z)}` attached to an additive map `ψ` of angles. -/
noncomputable def F (ψ : ℝ →+ ℝ) (z : ℂ) : ℂ := (‖z‖ : ℂ) * exp ((ψ (arg z) : ℂ) * I)

theorem F_zero (ψ : ℝ →+ ℝ) : F ψ 0 = 0 := by simp [F]

theorem norm_F (ψ : ℝ →+ ℝ) (z : ℂ) : ‖F ψ z‖ = ‖z‖ := by
  simp [F, norm_exp_ofReal_mul_I]

theorem F_id (z : ℂ) : F (AddMonoidHom.id ℝ) z = z := by
  simp [F, norm_mul_exp_arg_mul_I]

section
variable (ψ : ℝ →+ ℝ) (hψ : ψ (2 * Real.pi) = 2 * Real.pi)
include hψ

theorem exp_congr {a b : ℝ} (h : (a : Real.Angle) = b) :
    exp ((ψ a : ℂ) * I) = exp ((ψ b : ℂ) * I) := by
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 h
  have ha : a = b + k • (2 * Real.pi) := by rw [zsmul_eq_mul]; linarith
  have h1 : ψ a = ψ b + (k : ℝ) * (2 * Real.pi) := by
    rw [ha, map_add, map_zsmul, hψ, zsmul_eq_mul]
  have h2 : ((ψ b + (k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * I =
      (ψ b : ℂ) * I + (k : ℂ) * (2 * (Real.pi : ℂ) * I) := by
    push_cast; ring
  rw [h1, h2, exp_add, exp_int_mul_two_pi_mul_I, mul_one]

theorem arg_F {z : ℂ} (hz : z ≠ 0) : (arg (F ψ z) : Real.Angle) = ψ (arg z) := by
  unfold F
  rw [arg_real_mul _ (norm_pos_iff.2 hz), arg_exp_mul_I, Real.Angle.coe_toIocMod]

theorem F_mul (z w : ℂ) : F ψ (z * w) = F ψ z * F ψ w := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp [F]
  rcases eq_or_ne w 0 with rfl | hw
  · simp [F]
  have h' : (arg (z * w) : Real.Angle) = ((arg z + arg w : ℝ) : Real.Angle) := by
    rw [arg_mul_coe_angle hz hw, Real.Angle.coe_add]
  unfold F
  rw [exp_congr ψ hψ h', map_add, norm_mul]
  push_cast
  rw [add_mul, exp_add]
  ring

theorem F_neg (z : ℂ) : F ψ (-z) = -F ψ z := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp [F]
  have h' : (arg (-z) : Real.Angle) = ((arg z + Real.pi : ℝ) : Real.Angle) := by
    rw [arg_neg_coe_angle hz, Real.Angle.coe_add]
  have hpi : ψ Real.pi = Real.pi := by
    have : ψ (2 * Real.pi) = 2 * ψ Real.pi := by
      rw [two_mul, map_add, two_mul]
    linarith
  unfold F
  rw [exp_congr ψ hψ h', map_add, hpi, norm_neg]
  push_cast
  rw [add_mul, exp_add, exp_pi_mul_I]
  ring

theorem F_one : F ψ 1 = 1 := by simp [F]

theorem F_ofReal (r : ℝ) : F ψ (r : ℂ) = r := by
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · have h1 : (r : ℂ) = -((-r : ℝ) : ℂ) := by push_cast; ring
    rw [h1, F_neg ψ hψ]
    unfold F
    rw [arg_ofReal_of_nonneg (by linarith), Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    simp
  · simp [F]
  · unfold F
    rw [arg_ofReal_of_nonneg hr.le, Complex.norm_real, Real.norm_of_nonneg hr.le]
    simp

theorem F_real_mul (r : ℝ) (z : ℂ) : F ψ ((r : ℂ) * z) = r * F ψ z := by
  rw [F_mul ψ hψ, F_ofReal ψ hψ]

theorem F_conj (z : ℂ) : F ψ (conj z) = conj (F ψ z) := by
  have h' : (arg (conj z) : Real.Angle) = ((-arg z : ℝ) : Real.Angle) := by
    rw [arg_conj_coe_angle, Real.Angle.coe_neg]
  unfold F
  rw [exp_congr ψ hψ h', map_neg, Complex.norm_conj, map_mul, Complex.conj_ofReal,
    ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  simp only [mul_neg, neg_mul]

theorem F_comp (φ : ℝ →+ ℝ) (hφ : φ (2 * Real.pi) = 2 * Real.pi) (z : ℂ) :
    F ψ (F φ z) = F (ψ.comp φ) z := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp [F]
  have h := arg_F φ hφ hz
  rw [F, exp_congr ψ hψ h, norm_F]
  rfl

end

theorem exists_ell : ∃ ℓ : ℝ →ₗ[ℚ] ℚ, ℓ 1 = 1 ∧ ℓ Real.pi = 0 := by
  have hv : (1 : ℝ) ∉ Submodule.span ℚ {Real.pi} := by
    intro h
    obtain ⟨q, hq⟩ := Submodule.mem_span_singleton.1 h
    rw [Rat.smul_def] at hq
    apply irrational_pi.ne_rat q⁻¹
    rw [Rat.cast_inv]
    exact eq_inv_of_mul_eq_one_right hq
  obtain ⟨f, hf1, hfker⟩ := Submodule.exists_le_ker_of_notMem hv
  have hpi : f Real.pi = 0 :=
    LinearMap.mem_ker.1 (hfker (Submodule.mem_span_singleton_self _))
  refine ⟨(f 1)⁻¹ • f, ?_, ?_⟩
  · simp [hf1]
  · simp [hpi]

end OMA.P_mo_486978

open OMA.P_mo_486978

theorem OMA.solution : type_of% @OMA.S_mo_486978.main := by
  obtain ⟨ℓ, hℓ1, hℓπ⟩ := exists_ell
  have hℓq : ∀ q : ℚ, ℓ ((q : ℝ) * Real.pi) = 0 := fun q => by
    rw [← Rat.smul_def, map_smul, hℓπ, smul_zero]
  let ψ : ℝ →+ ℝ :=
    { toFun := fun x => x + (ℓ x : ℝ) * Real.pi
      map_zero' := by simp
      map_add' := by intro x y; simp only [map_add, Rat.cast_add]; ring }
  let φ : ℝ →+ ℝ :=
    { toFun := fun x => x - (ℓ x : ℝ) * Real.pi
      map_zero' := by simp
      map_add' := by intro x y; simp only [map_add, Rat.cast_add]; ring }
  have hψa : ∀ x, ψ x = x + (ℓ x : ℝ) * Real.pi := fun x => rfl
  have hφa : ∀ x, φ x = x - (ℓ x : ℝ) * Real.pi := fun x => rfl
  have h2 : ℓ (2 * Real.pi) = 0 := by
    have := hℓq 2
    simpa using this
  have hψ : ψ (2 * Real.pi) = 2 * Real.pi := by rw [hψa, h2]; simp
  have hφ : φ (2 * Real.pi) = 2 * Real.pi := by rw [hφa, h2]; simp
  have hφψ : φ.comp ψ = AddMonoidHom.id ℝ := by
    ext x
    simp only [AddMonoidHom.comp_apply, AddMonoidHom.id_apply, hφa, hψa, map_add, hℓq,
      add_zero]
    ring
  have hψφ : ψ.comp φ = AddMonoidHom.id ℝ := by
    ext x
    have hneg : ℓ (-((ℓ x : ℝ) * Real.pi)) = 0 := by rw [map_neg, hℓq, neg_zero]
    simp only [AddMonoidHom.comp_apply, AddMonoidHom.id_apply, hφa, hψa, sub_eq_add_neg,
      map_add, hneg, add_zero]
    ring
  have hgf : ∀ z, F φ (F ψ z) = z := fun z => by rw [F_comp φ hφ ψ hψ, hφψ, F_id]
  have hfg : ∀ z, F ψ (F φ z) = z := fun z => by rw [F_comp ψ hψ φ hφ, hψφ, F_id]
  refine ⟨fun u v => F φ (F ψ u + F ψ v), ?_, ?_, ?_⟩
  · unfold IsVectorSpaceAdd
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro u v w
      simp only [hfg, add_assoc]
    · intro u v
      simp only [add_comm]
    · refine ⟨0, fun u => ?_, fun u => ⟨-u, ?_⟩⟩
      · simp only [F_zero, zero_add, hgf]
      · simp only [F_neg ψ hψ, add_neg_cancel, F_zero]
    · intro r u v
      simp only [Complex.real_smul, F_real_mul ψ hψ, ← mul_add, F_real_mul φ hφ]
    · intro r s u
      simp only [Complex.real_smul, F_real_mul ψ hψ, ← add_mul]
      rw [← Complex.ofReal_add, F_real_mul φ hφ, hgf]
  · intro T u v
    obtain ⟨a, ha | ha⟩ := linear_isometry_complex T
    · subst ha
      simp only [rotation_apply]
      rw [F_mul ψ hψ, F_mul ψ hψ, ← mul_add, F_mul φ hφ, hgf]
    · subst ha
      simp only [LinearIsometryEquiv.trans_apply, rotation_apply, conjLIE_apply]
      rw [F_mul ψ hψ, F_mul ψ hψ, F_conj ψ hψ, F_conj ψ hψ, ← mul_add, ← map_add,
        F_mul φ hφ, hgf, F_conj φ hφ]
  · intro h
    have hh := congrFun (congrFun h (exp (((1 : ℝ) : ℂ) * I))) (exp (((-1 : ℝ) : ℂ) * I))
    have key : F ψ (exp (((1 : ℝ) : ℂ) * I)) + F ψ (exp (((-1 : ℝ) : ℂ) * I)) =
        F ψ (exp (((1 : ℝ) : ℂ) * I) + exp (((-1 : ℝ) : ℂ) * I)) := by
      rw [← hh, hfg]
    have hexp : ∀ θ : ℝ, F ψ (exp ((θ : ℂ) * I)) = exp ((ψ θ : ℂ) * I) := by
      intro θ
      have hθ : (arg (exp ((θ : ℂ) * I)) : Real.Angle) = θ := by
        rw [arg_exp_mul_I, Real.Angle.coe_toIocMod]
      rw [F, exp_congr ψ hψ hθ, norm_exp_ofReal_mul_I]
      simp
    have hsum : ∀ θ : ℝ, exp ((θ : ℂ) * I) + exp (((-θ : ℝ) : ℂ) * I) =
        ((2 * Real.cos θ : ℝ) : ℂ) := by
      intro θ
      push_cast
      rw [Complex.two_cos]
    rw [hexp, hexp, map_neg, hsum, hsum, F_ofReal ψ hψ] at key
    rw [hψa, hℓ1, Rat.cast_one, one_mul, Real.cos_add_pi] at key
    have hc : Real.cos 1 = 0 := by
      have := Complex.ofReal_injective key
      linarith
    have hpos : 0 < Real.cos 1 := by
      apply Real.cos_pos_of_mem_Ioo
      constructor <;> linarith [Real.pi_gt_three]
    linarith
