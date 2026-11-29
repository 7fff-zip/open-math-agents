import OMAReductions.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R3

/-!
# Regular positive roots of a polynomial system

For each charge introduce one reciprocal-distance variable. Three cubic-in-these
variables field equations and n inverse-distance equations have total degree at
most four. On the positive branch the n distance equations have an invertible
diagonal block. Eliminating that block in the linearized system gives the
derivative of the Coulomb field.
-/

open Arxiv.«2607.27197» InnerProductSpace
open scoped RealInnerProductSpace Gradient

namespace OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R3_H2_R1

/-- The Coulomb field and its linearization in reciprocal-distance coordinates. -/
def H1 : Prop :=
  ∀ (n : ℕ) (q : Fin n → ℝ) (a : Fin n → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)), x ∈ nondegenerateEquilibria q a →
    let u := fun j => ‖x - a j‖⁻¹
    (∑ j, (q j * u j ^ 3) • (x - a j)) = 0 ∧
    ∀ v : EuclideanSpace ℝ (Fin 3),
      (∑ j, ((q j * u j ^ 3) • v +
        (3 * q j * u j ^ 2 * (-(u j ^ 3 * ⟪x - a j, v⟫))) • (x - a j))) = 0 → v = 0

/-- Bound the positive real roots with trivial Jacobian kernel of a specific
degree-four polynomial system with integer parameters. -/
def H2 : Prop :=
  ∃ C d : ℕ, ∀ (n : ℕ), 0 < n → ∀ (p : Fin n → ℤ) (b : Fin n → Fin 3 → ℤ),
    Function.Injective b → (∀ j, p j ≠ 0) →
    let a : Fin n → EuclideanSpace ℝ (Fin 3) := fun j => WithLp.toLp 2 (fun k => (b j k : ℝ))
    {z : EuclideanSpace ℝ (Fin 3) × (Fin n → ℝ) |
      (∀ j, 0 < z.2 j ∧ z.2 j ^ 2 * ‖z.1 - a j‖ ^ 2 = 1) ∧
      (∑ j, ((p j : ℝ) * z.2 j ^ 3) • (z.1 - a j)) = 0 ∧
      ∀ (v : EuclideanSpace ℝ (Fin 3)) (w : Fin n → ℝ),
        (∀ j, z.2 j * ‖z.1 - a j‖ ^ 2 * w j +
          z.2 j ^ 2 * ⟪z.1 - a j, v⟫ = 0) →
        (∑ j, (((p j : ℝ) * z.2 j ^ 3) • v +
          (3 * (p j : ℝ) * z.2 j ^ 2 * w j) • (z.1 - a j))) = 0 →
        v = 0 ∧ w = 0}.encard ≤ (C * n ^ d : ℕ)

/- The norm and potential derivative calculations adapt the merged
collinear Maxwell reduction by Alewawa, which credited brandonyee-cs. -/

section Proof

private lemma charge_hasGradient (q : ℝ) (a x : (EuclideanSpace ℝ (Fin 3))) (hxa : x ≠ a) :
    HasGradientAt (fun y : (EuclideanSpace ℝ (Fin 3)) => q / dist y a) ((-q / ‖x-a‖^3) • (x-a)) x := by
  have hn : ‖x-a‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxa)
  have hs : HasFDerivAt (fun y : (EuclideanSpace ℝ (Fin 3)) => ‖y-a‖^2) (2 • innerSL ℝ (x-a)) x := by
    simpa using ((hasFDerivAt_id x).sub_const a).norm_sq
  have hd : HasFDerivAt (fun y : (EuclideanSpace ℝ (Fin 3)) => ‖y-a‖) (‖x-a‖⁻¹ • innerSL ℝ (x-a)) x := by
    convert! hs.sqrt (pow_ne_zero 2 hn) using 1
    · funext y; exact (Real.sqrt_sq (norm_nonneg _)).symm
    · simp only [Real.sqrt_sq (norm_nonneg _), ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
      congr 1
      field_simp
      norm_num
  have hi := ((hasDerivAt_inv hn).comp_hasFDerivAt x hd).const_mul q
  apply hasGradientAt_iff_hasFDerivAt.mpr
  convert! hi using 1
  ext v
  simp [div_eq_mul_inv, toDual_apply_apply, smul_smul]
  field_simp [hn]
  simp

private lemma potential_hasGradient {n : ℕ} (q : Fin n → ℝ) (a : Fin n → (EuclideanSpace ℝ (Fin 3))) (x : (EuclideanSpace ℝ (Fin 3))) (hx : x ∉ Set.range a) :
    HasGradientAt (Arxiv.«2607.27197».potential q a) (-((∑ j, (q j / ‖x - a j‖^3) • (x - a j)))) x := by
  have hn (j : Fin n) : x ≠ a j := fun h => hx ⟨j, h.symm⟩
  apply hasGradientAt_iff_hasFDerivAt.mpr
  have hf : Arxiv.«2607.27197».potential q a = fun y => ∑ j, q j / dist y (a j) := rfl
  rw [hf]
  have := HasFDerivAt.fun_sum (u := Finset.univ) (fun j _ => (charge_hasGradient (q j) (a j) x (hn j)).hasFDerivAt)
  have key : (toDual ℝ (EuclideanSpace ℝ (Fin 3))) (-((∑ j, (q j / ‖x - a j‖^3) • (x - a j)))) =
      ∑ i, (toDual ℝ (EuclideanSpace ℝ (Fin 3))) ((-q i / ‖x - a i‖ ^ 3) • (x - a i)) := by
    rw [← Finset.sum_neg_distrib, map_sum]
    simp only [neg_div, neg_smul]
  rw [key]
  exact this

private lemma norm_sub_hasFDerivAt (a x : (EuclideanSpace ℝ (Fin 3))) (hxa : x ≠ a) :
    HasFDerivAt (fun y : (EuclideanSpace ℝ (Fin 3)) => ‖y-a‖) (‖x-a‖⁻¹ • innerSL ℝ (x-a)) x := by
  have hn : ‖x-a‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxa)
  have hs : HasFDerivAt (fun y : (EuclideanSpace ℝ (Fin 3)) => ‖y-a‖^2) (2 • innerSL ℝ (x-a)) x := by
    simpa using ((hasFDerivAt_id x).sub_const a).norm_sq
  convert! hs.sqrt (pow_ne_zero 2 hn) using 1
  · funext y; exact (Real.sqrt_sq (norm_nonneg _)).symm
  · simp only [Real.sqrt_sq (norm_nonneg _), ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    congr 1
    field_simp
    norm_num

private lemma reciprocal_derivative (a x : EuclideanSpace ℝ (Fin 3)) (hxa : x ≠ a) :
    HasFDerivAt (fun y => ‖y - a‖⁻¹)
      (-(‖x - a‖⁻¹ ^ 3) • innerSL ℝ (x - a)) x := by
  have hn : ‖x - a‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxa)
  have hh := (hasDerivAt_inv hn).comp_hasFDerivAt x (norm_sub_hasFDerivAt a x hxa)
  have he : -(‖x - a‖ ^ 2)⁻¹ * ‖x - a‖⁻¹ = -(‖x - a‖⁻¹ ^ 3) := by
    rw [← inv_pow]
    ring
  simpa only [Function.comp_def, smul_smul, he] using hh

private lemma force_derivative (n : ℕ) (q : Fin n → ℝ)
    (a : Fin n → EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 3))
    (hx : x ∉ Set.range a) :
    ∃ D : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3),
      HasFDerivAt (fun y => ∑ j, (q j * ‖y - a j‖⁻¹ ^ 3) • (y - a j)) D x ∧
      ∀ v, D v = ∑ j, ((q j * ‖x - a j‖⁻¹ ^ 3) • v +
        (3 * q j * ‖x - a j‖⁻¹ ^ 2 *
          (-(‖x - a j‖⁻¹ ^ 3 * ⟪x - a j, v⟫))) • (x - a j)) := by
  let U : Fin n → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
    fun j => -(‖x - a j‖⁻¹ ^ 3) • innerSL ℝ (x - a j)
  let C : Fin n → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
    fun j => q j • ((3 * ‖x - a j‖⁻¹ ^ 2) • U j)
  have hC (j : Fin n) :
      HasFDerivAt (fun y => q j * ‖y - a j‖⁻¹ ^ 3) (C j) x := by
    have hu : x ≠ a j := fun h => hx ⟨j, h.symm⟩
    have hd := ((reciprocal_derivative (a j) x hu).pow 3).const_mul (q j)
    simpa [C, U, nsmul_eq_mul] using hd
  let A : Fin n → EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    fun j => (q j * ‖x - a j‖⁻¹ ^ 3) • ContinuousLinearMap.id ℝ _ + (C j).smulRight (x - a j)
  have hA (j : Fin n) :
      HasFDerivAt (fun y => (q j * ‖y - a j‖⁻¹ ^ 3) • (y - a j)) (A j) x :=
    (hC j).fun_smul ((hasFDerivAt_id x).sub_const (a j))
  refine ⟨∑ j, A j, HasFDerivAt.fun_sum (u := Finset.univ) (fun j _ => hA j), ?_⟩
  intro v
  simp only [FunLike.coe_sum, Finset.sum_apply, A, add_apply, FunLike.coe_smul,
    Pi.smul_apply, ContinuousLinearMap.coe_id', id_eq,
    ContinuousLinearMap.smulRight_apply, C, U, smul_eq_mul, innerSL_apply_apply]
  apply Finset.sum_congr rfl
  intro j _
  congr 2
  ring

theorem field_and_linearization : H1 := by
  intro n q a x hx
  have haway : x ∉ Set.range a := hx.1.1
  have hforce (y : EuclideanSpace ℝ (Fin 3)) (hy : y ∉ Set.range a) :
      HasGradientAt (potential q a) (-(∑ j, (q j * ‖y - a j‖⁻¹ ^ 3) • (y - a j))) y := by
    simpa only [div_eq_mul_inv, inv_pow] using potential_hasGradient q a y hy
  refine ⟨?_, ?_⟩
  · have hg := (hforce x haway).gradient
    rw [hx.1.2] at hg
    exact neg_eq_zero.mp hg.symm
  · intro v hv
    by_contra hne
    obtain ⟨D, hD, hDv⟩ := force_derivative n q a x haway
    have hkernel : D v = 0 := (hDv v).trans hv
    have hopen : IsOpen (Set.range a)ᶜ := (Set.finite_range a).isClosed.isOpen_compl
    have hev : fderiv ℝ (potential q a) =ᶠ[nhds x]
        fun y => -(innerSL ℝ (∑ j, (q j * ‖y - a j‖⁻¹ ^ 3) • (y - a j))) := by
      filter_upwards [hopen.mem_nhds haway] with y hy
      rw [(hforce y hy).hasFDerivAt.fderiv]
      ext w
      simp [toDual_apply_apply, innerSL_apply_apply]
    have hF : HasFDerivAt
        (fun y => -(innerSL ℝ (∑ j, (q j * ‖y - a j‖⁻¹ ^ 3) • (y - a j))))
        (-((innerSL ℝ).comp D)) x :=
      (((innerSL ℝ : EuclideanSpace ℝ (Fin 3) →L[ℝ]
        EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt).comp x hD).neg
    obtain ⟨w, hw⟩ := hx.2 v hne
    apply hw
    rw [iteratedFDeriv_two_apply, hev.fderiv_eq, hF.fderiv]
    simp [hkernel]

theorem main : H1 → H2 → OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R3.H2 := by
  intro hfield hcount
  obtain ⟨C, d, hcount⟩ := hcount
  refine ⟨C, d, ?_⟩
  intro n hn p b hb hp
  let a : Fin n → EuclideanSpace ℝ (Fin 3) := fun j => WithLp.toLp 2 (fun k => (b j k : ℝ))
  let q : Fin n → ℝ := fun j => (p j : ℝ)
  let lift (x : EuclideanSpace ℝ (Fin 3)) := (x, fun j => ‖x - a j‖⁻¹)
  refine (Set.encard_le_encard_of_injOn (f := lift) ?_ ?_).trans (hcount n hn p b hb hp)
  · intro x hx
    have hr (j : Fin n) : 0 < ‖x - a j‖ :=
      norm_pos_iff.mpr (sub_ne_zero.mpr fun h => hx.1.1 ⟨j, h.symm⟩)
    obtain ⟨hzero, hreg⟩ := hfield n q a x hx
    refine ⟨fun j => ⟨inv_pos.mpr (hr j), ?_⟩, hzero, ?_⟩
    · change (‖x - a j‖⁻¹) ^ 2 * ‖x - a j‖ ^ 2 = 1
      field_simp [(hr j).ne']
    · intro v w hdist hforce
      have hw (j : Fin n) : w j = -(‖x - a j‖⁻¹ ^ 3 * ⟪x - a j, v⟫) := by
        have h := hdist j
        change ‖x - a j‖⁻¹ * ‖x - a j‖ ^ 2 * w j +
          ‖x - a j‖⁻¹ ^ 2 * ⟪x - a j, v⟫ = 0 at h
        field_simp [(hr j).ne'] at h ⊢
        linarith
      have hv : v = 0 := hreg v (by
        change (∑ j, ((q j * ‖x - a j‖⁻¹ ^ 3) • v +
          (3 * q j * ‖x - a j‖⁻¹ ^ 2 * w j) • (x - a j))) = 0 at hforce
        simpa only [hw] using hforce)
      exact ⟨hv, funext (fun j => by simp [hw j, hv])⟩
  · intro x _ y _ h
    exact congrArg Prod.fst h

end Proof

end OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R3_H2_R1
