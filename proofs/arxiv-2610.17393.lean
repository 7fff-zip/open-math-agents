import OMAStatements.S_arxiv_2610_17393
import Mathlib

/-!
# Radial convexity of order three does not characterize matrix monotonicity

An explicit rational function is radially convex of order three on positive definite matrices
(endpoint factorization, interpolation and endpoint positivity), while an exact finite
certificate shows it is monotone in neither Loewner direction in degree three.

Source of the Lean proof: the-omega-institute/trureturing, modules
D5/S3/Quantum/Matrix/CzerwinskaFrancoMerinoCounterexample.lean and its dependencies, at commit 2f6852af52bff80c0ef75470fe248a9cc2b8e2b6.
Copyright the trureturing contributors. Used and adapted under the Apache License, Version 2.0
(http://www.apache.org/licenses/LICENSE-2.0). Changes: Only the declarations used in the counterexample are included. The proof is
adapted to this Mathlib version and linked to the statement definitions.
-/

section

namespace D5.S3.Quantum.Matrix.CfmResolventInterpolation

open _root_.Matrix
open scoped ComplexOrder Matrix.Norms.L2Operator

private def e₁ (y : Fin 3 → ℝ) : ℝ := y 0 + y 1 + y 2
private def e₂ (y : Fin 3 → ℝ) : ℝ := y 0 * y 1 + y 0 * y 2 + y 1 * y 2
private def e₃ (y : Fin 3 → ℝ) : ℝ := y 0 * y 1 * y 2
private def denominator (y : Fin 3 → ℝ) : ℝ := 1 + e₁ y + e₂ y + e₃ y

private theorem denominator_factor (y : Fin 3 → ℝ) :
    denominator y = (y 0 + 1) * (y 1 + 1) * (y 2 + 1) := by
  simp only [denominator, e₁, e₂, e₃]
  ring

private theorem scalar_interpolation (y : Fin 3 → ℝ) (hy : ∀ i, 2 < y i) :
    ∃ c₁ c₂ c₃ : ℝ, |c₁| ≤ 1 ∧ |c₂| ≤ 2 ∧ |c₃| ≤ 2 ∧
      (∀ i, (y i - 1)⁻¹ * (y i + 1)⁻¹ =
        c₁ * ((y i - 1)⁻¹)^2 +
        c₂ * ((y i - 1)⁻¹ * (y i)⁻¹) + c₃ * ((y i)⁻¹)^2) ∧
      (∀ i, (y i)⁻¹ * (y i + 1)⁻¹ =
        (2*c₁) * ((y i - 1)⁻¹)^2 +
        (2*c₂-1) * ((y i - 1)⁻¹ * (y i)⁻¹) + (2*c₃) * ((y i)⁻¹)^2) := by
  let d := denominator y
  have hy0 := hy 0
  have hy1 := hy 1
  have hy2 := hy 2
  have hym0 : 0 < y 0 - 1 := by linarith
  have hym1 : 0 < y 1 - 1 := by linarith
  have hym2 : 0 < y 2 - 1 := by linarith
  have he1 : 0 < e₁ y := by dsimp [e₁]; linarith
  have he2 : 0 < e₂ y := by
    dsimp [e₂]
    positivity
  have he3 : 0 < e₃ y := by dsimp [e₃]; positivity
  have hd : 0 < d := by dsimp [d, denominator]; linarith
  let c₁ := ((y 0-1)*(y 1-1)*(y 2-1)) / d
  let c₂ := 2*(e₂ y-e₃ y) / d
  let c₃ := 2*e₃ y / d
  have h1 : |c₁| ≤ 1 := by
    rw [abs_of_nonneg (by dsimp [c₁]; positivity), div_le_one hd]
    dsimp [d]
    rw [denominator_factor]
    have h01 : (y 0-1)*(y 1-1) ≤ (y 0+1)*(y 1+1) := by nlinarith
    calc
      (y 0-1)*(y 1-1)*(y 2-1) ≤ (y 0+1)*(y 1+1)*(y 2-1) :=
        mul_le_mul_of_nonneg_right h01 (by linarith)
      _ ≤ (y 0+1)*(y 1+1)*(y 2+1) := by nlinarith
  have h2 : |c₂| ≤ 2 := by
    rw [abs_le]
    constructor <;> dsimp [c₂] <;>
      (first | apply (le_div_iff₀ hd).2 | apply (div_le_iff₀ hd).2) <;>
      dsimp [d, denominator] <;> linarith
  have h3 : |c₃| ≤ 2 := by
    rw [abs_of_nonneg (by dsimp [c₃]; positivity)]
    apply (div_le_iff₀ hd).2
    dsimp [d, denominator]
    linarith
  refine ⟨c₁, c₂, c₃, h1, h2, h3, ?_, ?_⟩
  all_goals
    intro i
    have hm : y i - 1 ≠ 0 := by have := hy i; linarith
    have hp : y i + 1 ≠ 0 := by have := hy i; linarith
    have hz : y i ≠ 0 := by have := hy i; linarith
    dsimp [c₁, c₂, c₃]
    field_simp
    fin_cases i <;> dsimp [d, denominator, e₁, e₂, e₃] <;> ring

private theorem inverse_cfc (C : Matrix (Fin 3) (Fin 3) ℂ) (hC : C.IsHermitian)
    (s : ℝ) (hs : ∀ x ∈ spectrum ℝ C, s - x ≠ 0) :
    (s • (1 : Matrix (Fin 3) (Fin 3) ℂ) - C)⁻¹ = cfc (fun x : ℝ => (s-x)⁻¹) C := by
  have hc : cfc (fun x : ℝ => s-x) C = s • (1 : Matrix (Fin 3) (Fin 3) ℂ) - C := by
    rw [cfc_sub _ _ C, cfc_const (p := IsSelfAdjoint) s C hC, cfc_id' (p := IsSelfAdjoint) ℝ C hC]
    simp [Algebra.algebraMap_eq_smul_one]
  rw [← hc, Matrix.nonsing_inv_eq_ringInverse, cfc_inv _ C hs]

private theorem norm_three_sq_le {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (a b c : ℝ) (x y z : E) :
    ‖a • x + b • y + c • z‖ ^ 2 ≤
      (a^2+b^2+c^2) * (‖x‖^2+‖y‖^2+‖z‖^2) := by
  have ht : ‖a • x + b • y + c • z‖ ≤ |a| *‖x‖ + |b| *‖y‖ + |c| *‖z‖ := by
    calc
      _ ≤ ‖a • x + b • y‖ + ‖c • z‖ := norm_add_le _ _
      _ ≤ (‖a • x‖ + ‖b • y‖) + ‖c • z‖ := by
        simpa only [add_comm, add_left_comm, add_assoc] using
          add_le_add_right (norm_add_le (a • x) (b • y)) ‖c • z‖
      _ = _ := by simp only [norm_smul, Real.norm_eq_abs]
  have ht' := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr ht
  have hxy := sq_nonneg (|a| *‖y‖ - |b| *‖x‖)
  have hxz := sq_nonneg (|a| *‖z‖ - |c| *‖x‖)
  have hyz := sq_nonneg (|b| *‖z‖ - |c| *‖y‖)
  nlinarith only [ht', hxy, hxz, hyz, sq_abs a, sq_abs b, sq_abs c]

theorem mixed_resolvent_control (C : Matrix (Fin 3) (Fin 3) ℂ) (hC : C.IsHermitian)
    (hspec : ∀ i, hC.eigenvalues i < 1)
    {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (L : Matrix (Fin 3) (Fin 3) ℂ →ₗ[ℝ] E) :
    let R := fun s : ℝ => (s • (1 : Matrix (Fin 3) (Fin 3) ℂ) - C)⁻¹
    ‖L (R 2 * R 4)‖^2 + ‖L (R 3 * R 4)‖^2 ≤
      54 * (‖L (R 2 * R 2)‖^2 + ‖L (R 2 * R 3)‖^2 + ‖L (R 3 * R 3)‖^2) := by
  let y : Fin 3 → ℝ := fun i => 3 - hC.eigenvalues i
  obtain ⟨a,b,c,ha,hb,hc,hi,hj⟩ := scalar_interpolation y (by intro i; dsimp [y]; linarith [hspec i])
  let R := fun s : ℝ => (s • (1 : Matrix (Fin 3) (Fin 3) ℂ) - C)⁻¹
  have hr (s : ℝ) (hs : 2 ≤ s) : R s = cfc (fun x : ℝ => (s-x)⁻¹) C := by
    apply inverse_cfc C hC s
    intro x hx
    obtain ⟨i,rfl⟩ := hC.spectrum_real_eq_range_eigenvalues ▸ hx
    linarith [hspec i]
  have hcont (f : ℝ → ℝ) : ContinuousOn f (spectrum ℝ C) :=
    (Matrix.finite_real_spectrum (A := C)).continuousOn f
  have hfirst : R 2 * R 4 = a • (R 2 * R 2) + b • (R 2 * R 3) + c • (R 3 * R 3) := by
    simp only [hr 2 (by norm_num), hr 3 (by norm_num), hr 4 (by norm_num)]
    simp only [← cfc_mul _ _ C (hcont _) (hcont _),
      ← cfc_const_mul _ _ C (hcont _), ← cfc_add C _ _ (hcont _) (hcont _)]
    apply cfc_congr
    intro x hx
    obtain ⟨i,rfl⟩ := hC.spectrum_real_eq_range_eigenvalues ▸ hx
    have hyi : y i - 1 = 2 - hC.eigenvalues i := by dsimp [y]; ring
    have hyi' : y i + 1 = 4 - hC.eigenvalues i := by dsimp [y]; ring
    simpa only [hyi, hyi', y, pow_two] using hi i
  have hsecond : R 3 * R 4 = (2*a) • (R 2 * R 2) + (2*b-1) • (R 2 * R 3) + (2*c) • (R 3 * R 3) := by
    simp only [hr 2 (by norm_num), hr 3 (by norm_num), hr 4 (by norm_num)]
    simp only [← cfc_mul _ _ C (hcont _) (hcont _),
      ← cfc_const_mul _ _ C (hcont _), ← cfc_add C _ _ (hcont _) (hcont _)]
    apply cfc_congr
    intro x hx
    obtain ⟨i,rfl⟩ := hC.spectrum_real_eq_range_eigenvalues ▸ hx
    have hyi : y i - 1 = 2 - hC.eigenvalues i := by dsimp [y]; ring
    have hyi' : y i + 1 = 4 - hC.eigenvalues i := by dsimp [y]; ring
    simpa only [hyi, hyi', y, pow_two] using hj i
  dsimp only
  change ‖L (R 2 * R 4)‖^2 + ‖L (R 3 * R 4)‖^2 ≤ _
  rw [hfirst, hsecond]
  simp only [map_add, map_smul]
  have h9 : a^2+b^2+c^2 ≤ 9 := by
    have ha' := (sq_le_sq₀ (abs_nonneg a) (by norm_num)).mpr ha
    have hb' := (sq_le_sq₀ (abs_nonneg b) (by norm_num)).mpr hb
    have hc' := (sq_le_sq₀ (abs_nonneg c) (by norm_num)).mpr hc
    simp only [sq_abs] at *
    linarith
  have h45 : (2*a)^2+(2*b-1)^2+(2*c)^2 ≤ 45 := by
    have ha' := abs_le.mp ha
    have hb' := abs_le.mp hb
    have hc' := abs_le.mp hc
    nlinarith [sq_nonneg (2*a), sq_nonneg (2*b-1), sq_nonneg (2*c)]
  have hs : 0 ≤ ‖L (R 2 * R 2)‖^2+‖L (R 2 * R 3)‖^2+‖L (R 3 * R 3)‖^2 := by positivity
  have hA := (norm_three_sq_le a b c (L (R 2 * R 2)) (L (R 2 * R 3)) (L (R 3 * R 3))).trans
    (mul_le_mul_of_nonneg_right h9 hs)
  have hB := (norm_three_sq_le (2*a) (2*b-1) (2*c) (L (R 2 * R 2)) (L (R 2 * R 3)) (L (R 3 * R 3))).trans
    (mul_le_mul_of_nonneg_right h45 hs)
  linarith

end D5.S3.Quantum.Matrix.CfmResolventInterpolation

end
section

noncomputable section

open _root_.Matrix Finset
open scoped ComplexOrder

namespace RHLinalg

variable {𝕜 : Type*} [RCLike 𝕜]
variable {n : Type*} [Fintype n] [DecidableEq n]

lemma trace_mul_nonneg_of_posSemidef {A B : Matrix n n 𝕜}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ RCLike.re (A * B).trace := by

  rw [hA.isHermitian.spectral_theorem, Unitary.conjStarAlgAut_apply, mul_assoc,
    trace_mul_comm, ← mul_assoc]
  set M := star (hA.isHermitian.eigenvectorUnitary : Matrix n n 𝕜) * B *
    (hA.isHermitian.eigenvectorUnitary : Matrix n n 𝕜) with hM_def

  have hM : M.PosSemidef := hB.conjTranspose_mul_mul_same _

  simp only [trace, diag_apply, mul_diagonal, Function.comp_apply, map_sum,
    RCLike.mul_re, RCLike.ofReal_re, RCLike.ofReal_im, mul_zero, sub_zero]
  refine Finset.sum_nonneg fun i _ => ?_
  exact mul_nonneg (RCLike.nonneg_iff.mp hM.diag_nonneg).1 (hA.eigenvalues_nonneg i)

end RHLinalg

end

end

section

noncomputable section
open _root_.Matrix Set Unitary Filter
open scoped ComplexInnerProductSpace ComplexOrder Topology
namespace D5.S3.Quantum.Matrix.CartesianVariance

def vectorize (n : ℕ) : (Matrix (Fin n) (Fin n) ℂ) ≃ₗ[ℂ] (EuclideanSpace ℂ (Fin n × Fin n)) :=
  (LinearEquiv.curry ℂ ℂ (Fin n) (Fin n)).symm.trans
    (WithLp.linearEquiv 2 ℂ (Fin n × Fin n → ℂ)).symm

theorem matrix_pairing {n : ℕ} (A B : (Matrix (Fin n) (Fin n) ℂ)) :
    inner ℂ (vectorize n A) (vectorize n B) = Matrix.trace (Aᴴ*B) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  change (∑ ij : Fin n × Fin n, B ij.1 ij.2 * star (A ij.1 ij.2)) =
    ∑ i, ∑ j, star (A j i)*B j i
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  exact mul_comm _ _

end D5.S3.Quantum.Matrix.CartesianVariance

end

end

section

noncomputable section

open Set
open scoped MatrixOrder ComplexOrder RealInnerProductSpace

namespace D5.S3.Quantum.Matrix.RadialConvexity

noncomputable def matFun {n : ℕ} (f : ℝ → ℝ)
    (A : _root_.Matrix (Fin n) (Fin n) ℂ) : _root_.Matrix (Fin n) (Fin n) ℂ :=
  cfc f A

def frobeniusNorm {n : ℕ} (A : _root_.Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  ‖CartesianVariance.vectorize n A‖

def RadiallyConvexOrder (n : ℕ) (f : ℝ → ℝ) : Prop :=
  ∀ A C B : _root_.Matrix (Fin n) (Fin n) ℂ,
    A.PosDef → C.PosDef → B.PosDef → A ≤ C → C ≤ B →
    frobeniusNorm (matFun f C - matFun f A) ≤
        frobeniusNorm (matFun f B - matFun f A) ∧
      frobeniusNorm (matFun f B - matFun f C) ≤
        frobeniusNorm (matFun f B - matFun f A)

def MatrixMonotoneDegree (n : ℕ) (f : ℝ → ℝ) : Prop :=
  (∀ A B : _root_.Matrix (Fin n) (Fin n) ℂ,
    A.PosDef → B.PosDef → A ≤ B → matFun f A ≤ matFun f B) ∨
  (∀ A B : _root_.Matrix (Fin n) (Fin n) ℂ,
    A.PosDef → B.PosDef → A ≤ B → matFun f B ≤ matFun f A)

section EndpointCriterion

variable {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [PartialOrder E] [IsOrderedAddMonoid E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

def EndpointDerivativePositive (s : Set E) (g : E → F) (D : E → E →L[ℝ] F) : Prop :=
  ∀ U ∈ s, ∀ V ∈ s, U ≤ V → ∀ K : E, 0 ≤ K →
    0 ≤ ⟪g V - g U, D U K⟫ ∧ 0 ≤ ⟪g V - g U, D V K⟫

private theorem norm_sub_le_of_segment_derivative
    {g : ℝ → F} {v : ℝ → F} {a : F}
    (hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt g (v t) t)
    (hp : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ ⟪g t - a, v t⟫) :
    ‖g 0 - a‖ ≤ ‖g 1 - a‖ := by
  have hd' (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) := ((hd t ht).sub_const a).norm_sq
  have hc : ContinuousOn (fun t => ‖g t - a‖ ^ 2) (Icc (0 : ℝ) 1) :=
    fun t ht => (hd' t ht).continuousAt.continuousWithinAt
  have hm : MonotoneOn (fun t => ‖g t - a‖ ^ 2) (Icc (0 : ℝ) 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) hc
    · intro t ht
      exact (hd' t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hd' t (interior_subset ht)).deriv]
      exact mul_nonneg (by norm_num) (hp t (interior_subset ht))
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    (hm (by constructor <;> norm_num) (by constructor <;> norm_num) (by norm_num))

theorem radial_inequalities_of_endpoint_derivative
    (s : Set E) (g : E → F) (D : E → E →L[ℝ] F)
    (hsegment : ∀ U ∈ s, ∀ V ∈ s, U ≤ V → ∀ t ∈ Icc (0 : ℝ) 1,
      U + t • (V - U) ∈ s ∧ U ≤ U + t • (V - U) ∧ U + t • (V - U) ≤ V)
    (hderiv : ∀ C ∈ s, HasFDerivAt g (D C) C)
    (hpositive : EndpointDerivativePositive s g D)
    {A C B : E} (hA : A ∈ s) (hC : C ∈ s) (hB : B ∈ s)
    (hAC : A ≤ C) (hCB : C ≤ B) :
    ‖g C - g A‖ ≤ ‖g B - g A‖ ∧ ‖g B - g C‖ ≤ ‖g B - g A‖ := by
  constructor
  · have hs (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) := hsegment C hC B hB hCB t ht
    have hd (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : HasDerivAt (fun t : ℝ => g (C + t • (B - C)))
        (D (C + t • (B - C)) (B - C)) t := by
      simpa only [id_eq, one_smul, Function.comp_def] using (hderiv _ (hs t ht).1).comp_hasDerivAt t
        (((hasDerivAt_id t).smul_const (B - C)).const_add C)
    have hp (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : 0 ≤ ⟪g (C + t • (B - C)) - g A,
        D (C + t • (B - C)) (B - C)⟫ :=
      (hpositive A hA _ (hs t ht).1 (hAC.trans (hs t ht).2.1)
        (B - C) (sub_nonneg.mpr hCB)).2
    simpa using norm_sub_le_of_segment_derivative hd hp
  · have hs (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) := hsegment A hA C hC hAC t ht
    have hd (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : HasDerivAt (fun t : ℝ => g (A + t • (C - A)))
        (D (A + t • (C - A)) (C - A)) t := by
      simpa only [id_eq, one_smul, Function.comp_def] using (hderiv _ (hs t ht).1).comp_hasDerivAt t
        (((hasDerivAt_id t).smul_const (C - A)).const_add A)
    have hp (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : 0 ≤ ⟪g B - g (A + t • (C - A)),
        D (A + t • (C - A)) (C - A)⟫ :=
      (hpositive _ (hs t ht).1 B hB ((hs t ht).2.2.trans hCB)
        (C - A) (sub_nonneg.mpr hAC)).1
    have hd' (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) := ((hd t ht).const_sub (g B)).norm_sq
    have hc : ContinuousOn (fun t => ‖g B - g (A + t • (C - A))‖ ^ 2)
        (Icc (0 : ℝ) 1) :=
      fun t ht => (hd' t ht).continuousAt.continuousWithinAt
    have hm : AntitoneOn (fun t => ‖g B - g (A + t • (C - A))‖ ^ 2)
        (Icc (0 : ℝ) 1) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) hc
      · intro t ht
        exact (hd' t (interior_subset ht)).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [(hd' t (interior_subset ht)).deriv]
        simp only [inner_neg_right]
        nlinarith [hp t (interior_subset ht)]
    have he := hm (by constructor <;> norm_num) (by constructor <;> norm_num)
      (by norm_num : (0 : ℝ) ≤ 1)
    simp only [zero_smul, add_zero, one_smul, add_sub_cancel] at he
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp he

end EndpointCriterion

end D5.S3.Quantum.Matrix.RadialConvexity

end

end

section

noncomputable section
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
namespace D5.S3.Quantum.Matrix.CayleyResolvent
open _root_.Matrix

variable {n : ℕ}

def resolvent (s : ℝ) (X : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  (s • 1 - X)⁻¹

theorem inverse_antitone {P Q : Matrix (Fin n) (Fin n) ℂ}
    (hP : P.PosDef) (hQ : Q.PosDef) (h : P ≤ Q) : Q⁻¹ ≤ P⁻¹ := by
  simpa only [Matrix.nonsing_inv_eq_ringInverse] using
    CStarAlgebra.antitoneOn_ringInverse hP.isStrictlyPositive hQ.isStrictlyPositive h

private theorem resolvent_difference (s : ℝ) (U V : Matrix (Fin n) (Fin n) ℂ)
    (hU : (s • (1 : Matrix (Fin n) (Fin n) ℂ) - U).PosDef)
    (hV : (s • (1 : Matrix (Fin n) (Fin n) ℂ) - V).PosDef) :
    resolvent s V - resolvent s U = resolvent s U * (V-U) * resolvent s V := by
  have h := Matrix.inv_sub_inv
    (A := s • (1 : Matrix (Fin n) (Fin n) ℂ) - U) (B := s • 1 - V)
    ⟨fun _ => hV.isUnit, fun _ => hU.isUnit⟩
  have he : (s • (1 : Matrix (Fin n) (Fin n) ℂ) - V) - (s • 1 - U) = -(V-U) := by
    abel
  rw [he, mul_neg, neg_mul] at h
  simpa only [resolvent, neg_sub, neg_neg] using congrArg Neg.neg h

private theorem square_le_two {H : Matrix (Fin n) (Fin n) ℂ} (hH : 0 ≤ H)
    (h2 : H ≤ (2 : ℝ) • 1) : H * H ≤ (2 : ℝ) • H := by
  have hp : 0 ≤ H * ((2 : ℝ) • 1 - H) := by
    apply Commute.mul_nonneg hH (sub_nonneg.mpr h2)
    change H * ((2 : ℝ) • 1 - H) = ((2 : ℝ) • 1 - H) * H
    simp [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc]
  have he : H * ((2 : ℝ) • 1 - H) = (2 : ℝ) • H - H*H := by
    simp [mul_sub, mul_smul_comm]
  rw [he] at hp
  exact sub_nonneg.mp hp

private theorem lower_endpoint_factor (s : ℝ) (U V : Matrix (Fin n) (Fin n) ℂ)
    (hU : (s • (1 : Matrix (Fin n) (Fin n) ℂ) - U).PosDef)
    (hV : (s • (1 : Matrix (Fin n) (Fin n) ℂ) - V).PosDef)
    (hUV : U ≤ V) (hH : V-U ≤ (2 : ℝ) • 1)
    (hR : resolvent s V ≤ 1) :
    ∃ Z : Matrix (Fin n) (Fin n) ℂ, resolvent s V - resolvent s U = resolvent s U * Z * resolvent s U ∧
      V-U ≤ Z ∧ Z ≤ (3 : ℝ) • (V-U) := by
  let H := V-U
  have h0 : 0 ≤ H := sub_nonneg.mpr hUV
  have hr0 : 0 ≤ resolvent s V := hV.inv.posSemidef.nonneg
  have hpos : 0 ≤ H * resolvent s V * H :=
    (IsSelfAdjoint.of_nonneg h0).conjugate_nonneg hr0
  have hbound : H * resolvent s V * H ≤ (2 : ℝ) • H := by
    calc
      _ ≤ H * 1 * H := (IsSelfAdjoint.of_nonneg h0).conjugate_le_conjugate hR
      _ = H*H := by simp
      _ ≤ (2 : ℝ) • H := square_le_two h0 hH
  refine ⟨H + H*resolvent s V*H, ?_, le_add_of_nonneg_right hpos, ?_⟩
  · have hd := resolvent_difference s U V hU hV
    have hd' := resolvent_difference s V U hV hU
    have he : resolvent s V - resolvent s U = resolvent s V * H * resolvent s U := by
      dsimp [H]
      calc
        _ = -(resolvent s U - resolvent s V) := by abel
        _ = -(resolvent s V * (U-V) * resolvent s U) := by rw [hd']
        _ = _ := by noncomm_ring
    calc
      _ = resolvent s U * H * resolvent s V := hd
      _ = resolvent s U * H * resolvent s U +
          resolvent s U * H * (resolvent s V - resolvent s U) := by noncomm_ring
      _ = resolvent s U * H * resolvent s U +
          resolvent s U * H * (resolvent s V * H * resolvent s U) := by rw [he]
      _ = _ := by noncomm_ring
  · calc
      _ ≤ H + (2 : ℝ) • H := add_le_add_right hbound H
      _ = (3 : ℝ) • (V-U) := by dsimp [H]; module

private theorem upper_endpoint_factor (s : ℝ) (U V : Matrix (Fin n) (Fin n) ℂ)
    (hU : (s • (1 : Matrix (Fin n) (Fin n) ℂ) - U).PosDef)
    (hV : (s • (1 : Matrix (Fin n) (Fin n) ℂ) - V).PosDef)
    (hUV : U ≤ V) (hH : V-U ≤ (2 : ℝ) • 1)
    (hR : resolvent s V ≤ 1) :
    ∃ Z : Matrix (Fin n) (Fin n) ℂ, resolvent s V - resolvent s U = resolvent s V * Z * resolvent s V ∧
      (1/3 : ℝ) • (V-U) ≤ Z ∧ Z ≤ V-U := by
  let H := V-U
  let Q := CFC.sqrt H
  let M := 1 + Q * resolvent s V * Q
  have h0 : 0 ≤ H := sub_nonneg.mpr hUV
  have hQ : 0 ≤ Q := CFC.sqrt_nonneg H
  have hQQ : Q * Q = H := CFC.sqrt_mul_sqrt_self H h0
  have hr0 : 0 ≤ resolvent s V := hV.inv.posSemidef.nonneg
  have hm0 : 0 ≤ Q * resolvent s V * Q :=
    (IsSelfAdjoint.of_nonneg hQ).conjugate_nonneg hr0
  have hM : M.PosDef := Matrix.PosDef.one.add_posSemidef (Matrix.nonneg_iff_posSemidef.mp hm0)
  have h1M : (1 : Matrix (Fin n) (Fin n) ℂ) ≤ M := le_add_of_nonneg_right hm0
  have hM3 : M ≤ (3 : ℝ) • 1 := by
    have hb : Q * resolvent s V * Q ≤ H := by
      simpa only [mul_one, hQQ] using
        (IsSelfAdjoint.of_nonneg hQ).conjugate_le_conjugate hR
    calc
      M ≤ 1 + (2 : ℝ) • 1 := add_le_add_right (hb.trans hH) 1
      _ = (3 : ℝ) • 1 := by module
  have hi3 : ((3 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹ = (1/3 : ℝ) • 1 := by
    apply Matrix.inv_eq_right_inv
    norm_num [smul_mul_smul, smul_smul]
  have hp0 : (1/3 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℂ) ≤ M⁻¹ := by
    rw [← hi3]
    exact inverse_antitone hM (Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 3)) hM3
  have hp1 : M⁻¹ ≤ 1 := by
    simpa using inverse_antitone Matrix.PosDef.one hM h1M
  have hd := resolvent_difference s U V hU hV
  have hd' : resolvent s V - resolvent s U = resolvent s V * H * resolvent s U := by
    have he := resolvent_difference s V U hV hU
    dsimp [H]
    calc
      _ = -(resolvent s U - resolvent s V) := by abel
      _ = -(resolvent s V * (U-V) * resolvent s U) := by rw [he]
      _ = _ := by noncomm_ring
  have hinv : M⁻¹ = 1 - Q * resolvent s U * Q := by
    have hinner : (resolvent s V)⁻¹ + Q * (1 : Matrix (Fin n) (Fin n) ℂ)⁻¹ * Q =
        s • 1 - U := by
      rw [show (resolvent s V)⁻¹ = s • 1 - V from
        Matrix.nonsing_inv_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hV.isUnit)]
      simp only [inv_one, mul_one, hQQ]
      dsimp [H]
      abel
    have h := Matrix.add_mul_mul_inv_eq_sub (1 : Matrix (Fin n) (Fin n) ℂ)
      Q (resolvent s V) Q isUnit_one hV.inv.isUnit (by rw [hinner]; exact hU.isUnit)
    rw [hinner] at h
    simpa only [M, inv_one, one_mul, mul_one, resolvent] using h
  refine ⟨Q * M⁻¹ * Q, ?_, ?_, ?_⟩
  · rw [hinv]
    have he : Q * (1-Q*resolvent s U*Q) * Q = H-H*resolvent s U*H := by
      calc
        _ = Q*Q - (Q*Q)*resolvent s U*(Q*Q) := by noncomm_ring
        _ = _ := by rw [hQQ]
    rw [he]
    calc
      _ = resolvent s V * H * resolvent s U := hd'
      _ = resolvent s V * H * resolvent s V -
          resolvent s V * H * (resolvent s V - resolvent s U) := by noncomm_ring
      _ = resolvent s V * H * resolvent s V -
          resolvent s V * H * (resolvent s U * H * resolvent s V) := by rw [hd]
      _ = _ := by noncomm_ring
  · simpa only [mul_smul_comm, smul_mul_assoc, mul_one, hQQ] using
      (IsSelfAdjoint.of_nonneg hQ).conjugate_le_conjugate hp0
  · simpa only [mul_one, hQQ] using
      (IsSelfAdjoint.of_nonneg hQ).conjugate_le_conjugate hp1

theorem endpoint_resolvent_factors (s : ℝ) (hs : 2 ≤ s)
    (U V : Matrix (Fin n) (Fin n) ℂ)
    (hUl : (1 + U).PosDef) (hUr : (1 - U).PosDef)
    (hVr : (1 - V).PosDef) (hUV : U ≤ V) :
    (∃ Z : Matrix (Fin n) (Fin n) ℂ,
      resolvent s V - resolvent s U = resolvent s U * Z * resolvent s U ∧
      V-U ≤ Z ∧ Z ≤ (3 : ℝ) • (V-U)) ∧
    (∃ Z : Matrix (Fin n) (Fin n) ℂ,
      resolvent s V - resolvent s U = resolvent s V * Z * resolvent s V ∧
      (1/3 : ℝ) • (V-U) ≤ Z ∧ Z ≤ V-U) := by
  have hshift : (0 : ℝ) ≤ s-2 := sub_nonneg.mpr hs
  have hUp : (s • (1 : Matrix (Fin n) (Fin n) ℂ) - U).PosDef := by
    have ht := hUr.add_posSemidef (Matrix.PosSemidef.one.smul hshift)
    convert ht.add_posSemidef Matrix.PosSemidef.one using 1 <;> module
  have hVp : (s • (1 : Matrix (Fin n) (Fin n) ℂ) - V).PosDef := by
    have ht := hVr.add_posSemidef (Matrix.PosSemidef.one.smul hshift)
    convert ht.add_posSemidef Matrix.PosSemidef.one using 1 <;> module
  have hU0 : -(1 : Matrix (Fin n) (Fin n) ℂ) ≤ U := by
    have h := hUl.posSemidef.nonneg
    exact neg_le_iff_add_nonneg.mpr (by simpa [add_comm] using h)
  have hV1 : V ≤ 1 := sub_nonneg.mp hVr.posSemidef.nonneg
  have hH : V-U ≤ (2 : ℝ) • 1 := by
    calc
      V-U ≤ 1-(-1) := sub_le_sub hV1 hU0
      _ = (2 : ℝ) • 1 := by module
  have hR : resolvent s V ≤ 1 := by
    have h1 : (1 : Matrix (Fin n) (Fin n) ℂ) ≤ s • 1 - V := by
      apply sub_nonneg.mp
      have hnon : 0 ≤ (s-2) • (1 : Matrix (Fin n) (Fin n) ℂ) :=
        (Matrix.PosSemidef.one.smul hshift).nonneg
      convert add_nonneg hVr.posSemidef.nonneg hnon using 1 <;> module
    simpa [resolvent] using inverse_antitone Matrix.PosDef.one hVp h1
  exact ⟨lower_endpoint_factor s U V hUp hVp hUV hH hR,
    upper_endpoint_factor s U V hUp hVp hUV hH hR⟩

def cayley (A : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  1 - (2 : ℝ) • (A+1)⁻¹

theorem cayley_transport (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.PosDef) :
    (1+cayley A).PosDef ∧ (1-cayley A).PosDef ∧
      ∀ B : Matrix (Fin n) (Fin n) ℂ, B.PosDef → A ≤ B → cayley A ≤ cayley B := by
  have hP : (A+1).PosDef := hA.add Matrix.PosDef.one
  have hR := hP.inv
  have hleft := Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hP.isUnit)
  have hright := Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hP.isUnit)
  have hc : Commute A (A+1)⁻¹ := by
    change A*(A+1)⁻¹ = (A+1)⁻¹*A
    calc
      _ = (A+1)*(A+1)⁻¹ - (A+1)⁻¹ := by noncomm_ring
      _ = 1-(A+1)⁻¹ := by rw [hright]
      _ = (A+1)⁻¹*(A+1) - (A+1)⁻¹ := by rw [hleft]
      _ = _ := by noncomm_ring
  have hp : (A*(A+1)⁻¹).PosDef :=
    Matrix.IsStrictlyPositive.posDef ((hA.isStrictlyPositive.commute_iff hR.isStrictlyPositive).mp hc)
  have he : A*(A+1)⁻¹ = 1-(A+1)⁻¹ := by
    calc
      _ = (A+1)*(A+1)⁻¹ - (A+1)⁻¹ := by noncomm_ring
      _ = _ := by rw [hright]
  refine ⟨?_, ?_, ?_⟩
  · convert hp.smul (by norm_num : (0 : ℝ) < 2) using 1
    rw [he]
    dsimp [cayley]
    module
  · have h2 : (1 : Matrix (Fin n) (Fin n) ℂ) - cayley A = (2 : ℝ) • (A + 1)⁻¹ := by
      dsimp [cayley]
      module
    rw [h2]
    exact hR.smul (by norm_num : (0 : ℝ) < 2)
  · intro B hB hAB
    have hQ : (B+1).PosDef := hB.add Matrix.PosDef.one
    have hi := inverse_antitone hP hQ (add_le_add_left hAB 1)
    apply Matrix.le_iff.mpr
    have hn := (Matrix.le_iff.mp hi).smul (by norm_num : (0 : ℝ) ≤ 2)
    convert hn using 1 <;> dsimp [cayley] <;> module

theorem cayley_resolvent (s : ℝ) (hs : 2 ≤ s)
    (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.PosDef) :
    resolvent s (cayley A) =
      (A + 1) * ((s-1) • A + (s+1) • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹ := by
  have hP : (A+1).PosDef := hA.add Matrix.PosDef.one
  have hQ : ((s-1) • A + (s+1) • (1 : Matrix (Fin n) (Fin n) ℂ)).PosDef :=
    (hA.smul (by linarith : (0 : ℝ) < s-1)).add_posSemidef
      (Matrix.PosSemidef.one.smul (by linarith : (0 : ℝ) ≤ s+1))
  have hi := Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hP.isUnit)
  have hq := Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hQ.isUnit)
  have he : (s • (1 : Matrix (Fin n) (Fin n) ℂ) - cayley A) * (A+1) =
      (s-1) • A + (s+1) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
    dsimp [cayley]
    simp only [sub_mul, smul_mul_assoc, one_mul]
    rw [hi]
    module
  unfold resolvent
  apply Matrix.inv_eq_right_inv
  rw [← mul_assoc, he, hq]

end D5.S3.Quantum.Matrix.CayleyResolvent

end

end

section

noncomputable section
open _root_.Matrix Set
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator RealInnerProductSpace

namespace D5.S3.Quantum.Matrix.CfmRadialDerivative

open CayleyResolvent RadialConvexity CartesianVariance

variable {n : ℕ}

abbrev Mat (n : ℕ) := _root_.Matrix (Fin n) (Fin n) ℂ

def cayleyDomain (n : ℕ) : Set (Mat n) := {X | (1 + X).PosDef ∧ (1 - X).PosDef}

def resolventDerivative (s : ℝ) (X : Mat n) : Mat n →L[ℝ] Mat n :=
  ContinuousLinearMap.mulLeftRight ℝ (Mat n) (resolvent s X) (resolvent s X)

def resolventSum (ε : ℝ) (X : Mat n) : Mat n :=
  resolvent 2 X + resolvent 3 X - ε • resolvent 4 X

def resolventSumDerivative (ε : ℝ) (X : Mat n) : Mat n →L[ℝ] Mat n :=
  resolventDerivative 2 X + resolventDerivative 3 X - ε • resolventDerivative 4 X

private theorem shift_posdef (s : ℝ) (hs : 2 ≤ s) {X : Mat n}
    (hX : X ∈ cayleyDomain n) : (s • (1 : Mat n) - X).PosDef := by
  have h := hX.2.add_posSemidef (Matrix.PosSemidef.one.smul (by linarith : 0 ≤ s - 1))
  convert h using 1 <;> module

private theorem hasFDerivAt_resolvent (s : ℝ) (X : Mat n)
    (hX : (s • (1 : Mat n) - X).PosDef) :
    HasFDerivAt (resolvent s) (resolventDerivative s X) X := by
  rcases hX.isUnit with ⟨u, hu⟩
  have hi : HasFDerivAt Ring.inverse
      (-ContinuousLinearMap.mulLeftRight ℝ (Mat n)
        (Ring.inverse (s • (1 : Mat n) - X))
        (Ring.inverse (s • (1 : Mat n) - X))) (s • (1 : Mat n) - X) := by
    simpa only [← Ring.inverse_unit, hu] using hasFDerivAt_ringInverse (𝕜 := ℝ) u
  have hc := hi.comp X ((hasFDerivAt_id X).const_sub (s • (1 : Mat n)))
  have hfun : (Ring.inverse ∘ fun Y : Mat n => s • (1 : Mat n) - Y) = resolvent s := by
    ext Y
    simp [CayleyResolvent.resolvent, Matrix.nonsing_inv_eq_ringInverse, Function.comp_def]
  have hder : (-ContinuousLinearMap.mulLeftRight ℝ (Mat n)
      (Ring.inverse (s • (1 : Mat n) - X)) (Ring.inverse (s • (1 : Mat n) - X))).comp
      (-ContinuousLinearMap.id ℝ (Mat n)) = resolventDerivative s X := by
    ext K i j
    simp [resolventDerivative, CayleyResolvent.resolvent, Matrix.nonsing_inv_eq_ringInverse,
      ContinuousLinearMap.mulLeftRight_apply]
  rwa [hfun, hder] at hc

private theorem hasFDerivAt_resolventSum (ε : ℝ) {X : Mat n}
    (hX : X ∈ cayleyDomain n) :
    HasFDerivAt (resolventSum ε) (resolventSumDerivative ε X) X := by
  exact ((hasFDerivAt_resolvent 2 X (shift_posdef 2 (by norm_num) hX)).add
    (hasFDerivAt_resolvent 3 X (shift_posdef 3 (by norm_num) hX))).sub
      ((hasFDerivAt_resolvent 4 X (shift_posdef 4 (by norm_num) hX)).const_smul ε)

private theorem cayley_segment {U V : Mat n} (hU : U ∈ cayleyDomain n)
    (hV : V ∈ cayleyDomain n) (hUV : U ≤ V) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    U + t • (V - U) ∈ cayleyDomain n ∧
      U ≤ U + t • (V - U) ∧ U + t • (V - U) ≤ V := by
  have hH := (sub_nonneg.mpr hUV).posSemidef
  have hl : U ≤ U + t • (V - U) := by
    apply sub_nonneg.mp
    simpa using (hH.smul ht.1).nonneg
  have hr : U + t • (V - U) ≤ V := by
    apply sub_nonneg.mp
    convert (hH.smul (sub_nonneg.mpr ht.2)).nonneg using 1 <;> module
  have hp := hU.1.add_posSemidef (sub_nonneg.mpr hl).posSemidef
  have hq := hV.2.add_posSemidef (sub_nonneg.mpr hr).posSemidef
  refine ⟨⟨?_, ?_⟩, hl, hr⟩
  · convert hp using 1 <;> module
  · convert hq using 1 <;> module

private theorem resolventSum_hermitian (ε : ℝ) {X : Mat n}
    (hX : X ∈ cayleyDomain n) : (resolventSum ε X).IsHermitian := by
  exact (((shift_posdef 2 (by norm_num) hX).inv.isHermitian).add
    ((shift_posdef 3 (by norm_num) hX).inv.isHermitian)).sub
      (((shift_posdef 4 (by norm_num) hX).inv.isHermitian).smul (IsSelfAdjoint.all ε))

private theorem trace_sandwich_pairing (R H K : Mat n) :
    Matrix.trace (H * (R * K * R)) = Matrix.trace ((R * H * R) * K) := by
  calc
    _ = Matrix.trace ((H * R * K) * R) := by congr 1 <;> noncomm_ring
    _ = Matrix.trace (R * (H * R * K)) := Matrix.trace_mul_comm _ _
    _ = _ := by congr 1 <;> noncomm_ring

private theorem trace_derivative_pairing (ε : ℝ) (X H K : Mat n) :
    Matrix.trace (H * resolventSumDerivative ε X K) =
      Matrix.trace (resolventSumDerivative ε X H * K) := by
  simp only [resolventSumDerivative, resolventDerivative,
    ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.mulLeftRight_apply,
    mul_sub, mul_add, sub_mul, add_mul, mul_smul_comm, smul_mul_assoc,
    Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul]
  rw [trace_sandwich_pairing, trace_sandwich_pairing, trace_sandwich_pairing]

private def vectorizeReal (n : ℕ) : Mat n →L[ℝ] EuclideanSpace ℂ (Fin n × Fin n) :=
  ((vectorize n).toLinearMap.restrictScalars ℝ).toContinuousLinearMap

def EndpointPositive (n : ℕ) (ε : ℝ) : Prop :=
  ∀ U ∈ cayleyDomain n, ∀ V ∈ cayleyDomain n, U ≤ V →
    (resolventSumDerivative ε U (resolventSum ε V - resolventSum ε U)).PosSemidef ∧
    (resolventSumDerivative ε V (resolventSum ε V - resolventSum ε U)).PosSemidef

theorem radial_of_endpoint_positive (ε : ℝ)
    (hpositive : EndpointPositive n ε)
    {A C B : Mat n} (hA : A ∈ cayleyDomain n) (hC : C ∈ cayleyDomain n)
    (hB : B ∈ cayleyDomain n) (hAC : A ≤ C) (hCB : C ≤ B) :
    frobeniusNorm (resolventSum ε C - resolventSum ε A) ≤
        frobeniusNorm (resolventSum ε B - resolventSum ε A) ∧
      frobeniusNorm (resolventSum ε B - resolventSum ε C) ≤
        frobeniusNorm (resolventSum ε B - resolventSum ε A) := by
  letI : InnerProductSpace ℝ (EuclideanSpace ℂ (Fin n × Fin n)) :=
    InnerProductSpace.rclikeToReal ℂ _
  have hp (U : Mat n) (hU : U ∈ cayleyDomain n) (V : Mat n)
      (hV : V ∈ cayleyDomain n) (hUV : U ≤ V) (K : Mat n) (hK : 0 ≤ K) :
      0 ≤ ⟪vectorizeReal n (resolventSum ε V) - vectorizeReal n (resolventSum ε U),
        vectorizeReal n (resolventSumDerivative ε U K)⟫ ∧
      0 ≤ ⟪vectorizeReal n (resolventSum ε V) - vectorizeReal n (resolventSum ε U),
        vectorizeReal n (resolventSumDerivative ε V K)⟫ := by
    have hh := (resolventSum_hermitian ε hV).sub (resolventSum_hermitian ε hU)
    have pair (X : Mat n) :
        ⟪vectorizeReal n (resolventSum ε V) - vectorizeReal n (resolventSum ε U),
          vectorizeReal n (resolventSumDerivative ε X K)⟫ =
          (Matrix.trace (resolventSumDerivative ε X
            (resolventSum ε V - resolventSum ε U) * K)).re := by
      rw [← map_sub]
      change (inner ℂ (vectorize n _) (vectorize n _)).re = _
      rw [matrix_pairing, hh.eq, trace_derivative_pairing]
    rw [pair U, pair V]
    exact ⟨RHLinalg.trace_mul_nonneg_of_posSemidef (hpositive U hU V hV hUV).1 hK.posSemidef,
      RHLinalg.trace_mul_nonneg_of_posSemidef (hpositive U hU V hV hUV).2 hK.posSemidef⟩
  have h := radial_inequalities_of_endpoint_derivative (cayleyDomain n)
    (fun X => vectorizeReal n (resolventSum ε X))
    (fun X => (vectorizeReal n).comp (resolventSumDerivative ε X))
    (fun U hU V hV hUV t ht => cayley_segment hU hV hUV ht)
    (fun X hX => (vectorizeReal n).hasFDerivAt.comp X (hasFDerivAt_resolventSum ε hX))
    hp hA hC hB hAC hCB
  simpa only [← map_sub, vectorizeReal, frobeniusNorm,
    LinearMap.coe_toContinuousLinearMap', LinearMap.restrictScalars_apply,
    LinearEquiv.coe_coe] using h

end D5.S3.Quantum.Matrix.CfmRadialDerivative

end

end

section

noncomputable section
open _root_.Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace D5.S3.Quantum.Matrix.CfmEndpointPositivity

open CayleyResolvent CfmRadialDerivative CfmResolventInterpolation

private def quadratic (z : Fin 3 → ℂ) : Mat 3 →ₗ[ℝ] ℝ where
  toFun X := (star z ⬝ᵥ (X *ᵥ z)).re
  map_add' X Y := by simp [Matrix.add_mulVec, dotProduct_add]
  map_smul' r X := by simp [Matrix.smul_mulVec, dotProduct_smul]

private theorem quadratic_nonneg {H : Mat 3} (hH : 0 ≤ H) (z : Fin 3 → ℂ) :
    0 ≤ quadratic z H := (hH.posSemidef.dotProduct_mulVec_nonneg z).1

private theorem quadratic_mono {H K : Mat 3} (h : H ≤ K) (z : Fin 3 → ℂ) :
    quadratic z H ≤ quadratic z K := by
  have ht := quadratic_nonneg (sub_nonneg.mpr h) z
  simpa only [map_sub, sub_nonneg] using ht

private theorem quadratic_sandwich (R H : Mat 3) (hR : R.IsHermitian) (z : Fin 3 → ℂ) :
    quadratic z (R * H * R) = quadratic (R *ᵥ z) H := by
  simp only [quadratic, LinearMap.coe_mk, AddHom.coe_mk]
  simp only [Matrix.mulVec_mulVec, star_mulVec, ← dotProduct_mulVec, hR.eq, Matrix.mul_assoc]

private theorem quadratic_conjugate (R H : Mat 3) (z : Fin 3 → ℂ) :
    quadratic z (Rᴴ * H * R) = quadratic (R *ᵥ z) H := by
  simp only [quadratic, LinearMap.coe_mk, AddHom.coe_mk]
  simp only [Matrix.mulVec_mulVec, star_mulVec, ← dotProduct_mulVec, Matrix.mul_assoc]

private theorem quadratic_gram (Q X : Mat 3) (z : Fin 3 → ℂ) :
    quadratic z (Xᴴ * (Qᴴ * Q) * X) =
      ‖(WithLp.toLp 2 ((Q * X) *ᵥ z) : EuclideanSpace ℂ (Fin 3))‖^2 := by
  have he : Xᴴ * (Qᴴ * Q) * X = (Q*X)ᴴ * 1 * (Q*X) := by
    simp only [Matrix.conjTranspose_mul, Matrix.mul_one, Matrix.mul_assoc]
  rw [he, quadratic_conjugate]
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), EuclideanSpace.inner_eq_star_dotProduct]
  simp only [quadratic, LinearMap.coe_mk, AddHom.coe_mk, Matrix.one_mulVec, WithLp.ofLp_toLp]
  rw [dotProduct_comm]
  rfl

private def observe (Q : Mat 3) (z : Fin 3 → ℂ) :
    Mat 3 →ₗ[ℝ] EuclideanSpace ℂ (Fin 3) where
  toFun X := WithLp.toLp 2 ((Q * X) *ᵥ z)
  map_add' X Y := by
    apply WithLp.ofLp_injective
    simp [Matrix.mul_add, Matrix.add_mulVec]
  map_smul' r X := by
    apply WithLp.ofLp_injective
    simp [Matrix.mul_smul, Matrix.smul_mulVec]

private theorem mixed_quadratic_control (C H : Mat 3) (hC : C.IsHermitian)
    (hspec : ∀ i, hC.eigenvalues i < 1) (hH : 0 ≤ H) (z : Fin 3 → ℂ) :
    let P := resolvent 2 C
    let Q := resolvent 3 C
    let R := resolvent 4 C
    quadratic z ((P*R)ᴴ*H*(P*R)) + quadratic z ((Q*R)ᴴ*H*(Q*R)) ≤
      54 * (quadratic z ((P*P)ᴴ*H*(P*P)) +
        quadratic z ((P*Q)ᴴ*H*(P*Q)) + quadratic z ((Q*Q)ᴴ*H*(Q*Q))) := by
  let S := CFC.sqrt H
  have hS : Sᴴ = S := (CFC.sqrt_nonneg H).posSemidef.isHermitian.eq
  have hSS : Sᴴ*S = H := by rw [hS]; exact CFC.sqrt_mul_sqrt_self H hH
  have ht := mixed_resolvent_control C hC hspec (observe S z)
  simpa only [CayleyResolvent.resolvent, observe, LinearMap.coe_mk, AddHom.coe_mk,
    ← quadratic_gram, hSS] using ht

private theorem resolvents_commute (C : Mat 3) (s t : ℝ) :
    Commute (resolvent s C) (resolvent t C) := by
  have h : Commute (s • (1 : Mat 3) - C) (t • (1 : Mat 3) - C) := by
    change _ * _ = _ * _
    simp [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc]
    module
  simpa only [CayleyResolvent.resolvent, Matrix.nonsing_inv_eq_ringInverse] using h.ringInverse_ringInverse

private theorem resolvent_hermitian (C : Mat 3) (hC : C.IsHermitian) (s : ℝ) :
    (resolvent s C).IsHermitian := by
  exact ((Matrix.isHermitian_one.smul (show IsSelfAdjoint s from isSelfAdjoint_iff.mpr (star_trivial _))).sub hC).inv

private theorem endpoint_algebra (C H Z₂ Z₃ Z₄ : Mat 3)
    (hC : C.IsHermitian) (hspec : ∀ i, hC.eigenvalues i < 1) (hH : 0 ≤ H)
    (h₂l : (1/3 : ℝ) • H ≤ Z₂) (h₂u : Z₂ ≤ (3 : ℝ) • H)
    (h₃l : (1/3 : ℝ) • H ≤ Z₃) (h₃u : Z₃ ≤ (3 : ℝ) • H)
    (h₄l : (1/3 : ℝ) • H ≤ Z₄) (h₄u : Z₄ ≤ (3 : ℝ) • H) :
    let G := resolvent 2 C * Z₂ * resolvent 2 C +
      resolvent 3 C * Z₃ * resolvent 3 C -
      (1/20000 : ℝ) • (resolvent 4 C * Z₄ * resolvent 4 C)
    (resolventSumDerivative (1/20000 : ℝ) C G).PosSemidef := by
  let P := resolvent 2 C
  let Q := resolvent 3 C
  let R := resolvent 4 C
  let G := P*Z₂*P + Q*Z₃*Q - (1/20000 : ℝ) • (R*Z₄*R)
  have hP : P.IsHermitian := resolvent_hermitian C hC 2
  have hQ : Q.IsHermitian := resolvent_hermitian C hC 3
  have hR : R.IsHermitian := resolvent_hermitian C hC 4
  have hZ₂ : Z₂.IsHermitian :=
    ((smul_nonneg (by norm_num : (0:ℝ) ≤ 1/3) hH).trans h₂l).posSemidef.isHermitian
  have hZ₃ : Z₃.IsHermitian :=
    ((smul_nonneg (by norm_num : (0:ℝ) ≤ 1/3) hH).trans h₃l).posSemidef.isHermitian
  have hZ₄ : Z₄.IsHermitian :=
    ((smul_nonneg (by norm_num : (0:ℝ) ≤ 1/3) hH).trans h₄l).posSemidef.isHermitian
  have hG : G.IsHermitian := by
    have hp := Matrix.isHermitian_conjTranspose_mul_mul P hZ₂
    have hq := Matrix.isHermitian_conjTranspose_mul_mul Q hZ₃
    have hr := Matrix.isHermitian_conjTranspose_mul_mul R hZ₄
    rw [hP.eq] at hp
    rw [hQ.eq] at hq
    rw [hR.eq] at hr
    exact (hp.add hq).sub (hr.smul (show IsSelfAdjoint (1/20000 : ℝ) from isSelfAdjoint_iff.mpr (star_trivial _)))
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · have hp := Matrix.isHermitian_conjTranspose_mul_mul P hG
    have hq := Matrix.isHermitian_conjTranspose_mul_mul Q hG
    have hr := Matrix.isHermitian_conjTranspose_mul_mul R hG
    rw [hP.eq] at hp
    rw [hQ.eq] at hq
    rw [hR.eq] at hr
    exact (hp.add hq).sub (hr.smul (show IsSelfAdjoint (1/20000 : ℝ) from isSelfAdjoint_iff.mpr (star_trivial _)))
  · intro z
    have hPQ : P*Q = Q*P := (resolvents_commute C 2 3).eq
    have hPR : P*R = R*P := (resolvents_commute C 2 4).eq
    have hQR : Q*R = R*Q := (resolvents_commute C 3 4).eq
    change 0 ≤ star z ⬝ᵥ (resolventSumDerivative (1/20000 : ℝ) C G *ᵥ z)
    apply Complex.nonneg_iff.mpr
    constructor
    · change 0 ≤ quadratic z (resolventSumDerivative (1/20000 : ℝ) C G)
      have hl (Z : Mat 3) (hZ : (1/3 : ℝ) • H ≤ Z) (X : Mat 3) :
          (1/3 : ℝ) * quadratic (X *ᵥ z) H ≤ quadratic (X *ᵥ z) Z := by
        simpa only [map_smul, smul_eq_mul] using quadratic_mono hZ (X *ᵥ z)
      have hu (Z : Mat 3) (hZ : Z ≤ (3 : ℝ) • H) (X : Mat 3) :
          quadratic (X *ᵥ z) Z ≤ 3 * quadratic (X *ᵥ z) H := by
        simpa only [map_smul, smul_eq_mul] using quadratic_mono hZ (X *ᵥ z)
      have hn (X : Mat 3) := quadratic_nonneg hH (X *ᵥ z)
      have h54 := mixed_quadratic_control C H hC hspec hH z
      simp only [quadratic_conjugate] at h54
      have he : quadratic z (resolventSumDerivative (1/20000 : ℝ) C G) =
          quadratic ((P*P) *ᵥ z) Z₂ + quadratic ((P*Q) *ᵥ z) Z₃ +
          quadratic ((P*Q) *ᵥ z) Z₂ + quadratic ((Q*Q) *ᵥ z) Z₃ +
          (1/20000 : ℝ)^2 * quadratic ((R*R) *ᵥ z) Z₄ -
          (1/20000 : ℝ) * (quadratic ((P*R) *ᵥ z) Z₄ +
            quadratic ((Q*R) *ᵥ z) Z₄ + quadratic ((P*R) *ᵥ z) Z₂ +
            quadratic ((Q*R) *ᵥ z) Z₃) := by
        change quadratic z (P*G*P + Q*G*Q - (1/20000 : ℝ) • (R*G*R)) = _
        simp only [map_sub, map_add, map_smul, smul_eq_mul,
          quadratic_sandwich P _ hP, quadratic_sandwich Q _ hQ,
          quadratic_sandwich R _ hR, G]
        simp only [map_sub, map_add, map_smul, smul_eq_mul,
          quadratic_sandwich P _ hP, quadratic_sandwich Q _ hQ,
          quadratic_sandwich R _ hR, Matrix.mulVec_mulVec,
          ← hPQ, ← hPR, ← hQR]
        ring
      rw [he]
      have hl11 := hl Z₂ h₂l (P*P)
      have hl12 := hl Z₃ h₃l (P*Q)
      have hl21 := hl Z₂ h₂l (P*Q)
      have hl22 := hl Z₃ h₃l (Q*Q)
      have hl33 := hl Z₄ h₄l (R*R)
      have hu13 := hu Z₄ h₄u (P*R)
      have hu23 := hu Z₄ h₄u (Q*R)
      have hu31 := hu Z₂ h₂u (P*R)
      have hu32 := hu Z₃ h₃u (Q*R)
      change quadratic ((P*R) *ᵥ z) H + quadratic ((Q*R) *ᵥ z) H ≤
        54 * (quadratic ((P*P) *ᵥ z) H + quadratic ((P*Q) *ᵥ z) H +
          quadratic ((Q*Q) *ᵥ z) H) at h54
      linarith [hn (P*P), hn (P*Q), hn (Q*Q), hn (R*R)]
    · have hm : (resolventSumDerivative (1/20000 : ℝ) C G).IsHermitian := by
        have hp := Matrix.isHermitian_conjTranspose_mul_mul P hG
        have hq := Matrix.isHermitian_conjTranspose_mul_mul Q hG
        have hr := Matrix.isHermitian_conjTranspose_mul_mul R hG
        rw [hP.eq] at hp
        rw [hQ.eq] at hq
        rw [hR.eq] at hr
        exact (hp.add hq).sub (hr.smul (show IsSelfAdjoint (1/20000 : ℝ) from isSelfAdjoint_iff.mpr (star_trivial _)))
      have hsa : IsSelfAdjoint (star z ⬝ᵥ (resolventSumDerivative (1/20000 : ℝ) C G *ᵥ z)) := by
        change star (star z ⬝ᵥ (resolventSumDerivative (1/20000 : ℝ) C G *ᵥ z)) = _
        calc
          star (star z ⬝ᵥ (resolventSumDerivative (1/20000 : ℝ) C G *ᵥ z))
              = star (resolventSumDerivative (1/20000 : ℝ) C G *ᵥ z) ⬝ᵥ z :=
                (star_dotProduct (resolventSumDerivative (1/20000 : ℝ) C G *ᵥ z) z).symm
          _ = (star z ᵥ* (resolventSumDerivative (1/20000 : ℝ) C G)ᴴ) ⬝ᵥ z := by
                rw [Matrix.star_mulVec]
          _ = (star z ᵥ* resolventSumDerivative (1/20000 : ℝ) C G) ⬝ᵥ z := by
                rw [hm.eq]
          _ = star z ⬝ᵥ (resolventSumDerivative (1/20000 : ℝ) C G *ᵥ z) := by
                rw [Matrix.dotProduct_mulVec]
      exact ((Complex.im_eq_zero_iff_isSelfAdjoint _).mpr hsa).symm

private theorem domain_spectrum {C : Mat 3} (hC : C ∈ cayleyDomain 3) :
    ∃ h : C.IsHermitian, ∀ i, h.eigenvalues i < 1 := by
  have h : C.IsHermitian := by
    have ht := hC.1.isHermitian.sub Matrix.isHermitian_one
    simpa using ht
  refine ⟨h, ?_⟩
  have he : cfc (fun x : ℝ => 1-x) C = 1-C := by
    rw [cfc_sub _ _ C, cfc_const_one ℝ C, cfc_id' (p := IsSelfAdjoint) ℝ C h]
  have hp := (cfc_isStrictlyPositive_iff (p := IsSelfAdjoint) (fun x : ℝ => 1-x) C
    (by fun_prop) h).mp (by rw [he]; exact hC.2.isStrictlyPositive)
  intro i
  linarith [hp (h.eigenvalues i) (h.eigenvalues_mem_spectrum_real i)]

theorem endpoint_derivatives_positive (U V : Mat 3)
    (hU : U ∈ cayleyDomain 3) (hV : V ∈ cayleyDomain 3) (hUV : U ≤ V) :
    (resolventSumDerivative (1/20000 : ℝ) U
      (resolventSum (1/20000 : ℝ) V - resolventSum (1/20000 : ℝ) U)).PosSemidef ∧
    (resolventSumDerivative (1/20000 : ℝ) V
      (resolventSum (1/20000 : ℝ) V - resolventSum (1/20000 : ℝ) U)).PosSemidef := by
  have hf (s : ℝ) (hs : 2 ≤ s) := endpoint_resolvent_factors s hs U V hU.1 hU.2 hV.2 hUV
  have hH : 0 ≤ V-U := sub_nonneg.mpr hUV
  have hH13 : (1/3 : ℝ) • (V-U) ≤ V-U := by
    have ht : 0 ≤ (2/3 : ℝ) • (V-U) := smul_nonneg (by norm_num) hH
    apply sub_nonneg.mp
    convert ht using 1 <;> module
  have hH3 : V-U ≤ (3 : ℝ) • (V-U) := by
    have ht : 0 ≤ (2 : ℝ) • (V-U) := smul_nonneg (by norm_num) hH
    apply sub_nonneg.mp
    convert ht using 1 <;> module
  constructor
  · obtain ⟨Z₂,h₂,hl₂,hu₂⟩ := (hf 2 (by norm_num)).1
    obtain ⟨Z₃,h₃,hl₃,hu₃⟩ := (hf 3 (by norm_num)).1
    obtain ⟨Z₄,h₄,hl₄,hu₄⟩ := (hf 4 (by norm_num)).1
    obtain ⟨h,hspec⟩ := domain_spectrum hU
    have ht := endpoint_algebra U (V-U) Z₂ Z₃ Z₄ h hspec hH
      (hH13.trans hl₂) hu₂ (hH13.trans hl₃) hu₃ (hH13.trans hl₄) hu₄
    have he : resolventSum (1/20000 : ℝ) V - resolventSum (1/20000 : ℝ) U =
        resolvent 2 U*Z₂*resolvent 2 U + resolvent 3 U*Z₃*resolvent 3 U -
          (1/20000 : ℝ) • (resolvent 4 U*Z₄*resolvent 4 U) := by
      rw [← h₂, ← h₃, ← h₄]
      dsimp [resolventSum]
      module
    rwa [he]
  · obtain ⟨Z₂,h₂,hl₂,hu₂⟩ := (hf 2 (by norm_num)).2
    obtain ⟨Z₃,h₃,hl₃,hu₃⟩ := (hf 3 (by norm_num)).2
    obtain ⟨Z₄,h₄,hl₄,hu₄⟩ := (hf 4 (by norm_num)).2
    obtain ⟨h,hspec⟩ := domain_spectrum hV
    have ht := endpoint_algebra V (V-U) Z₂ Z₃ Z₄ h hspec hH
      hl₂ (hu₂.trans hH3) hl₃ (hu₃.trans hH3) hl₄ (hu₄.trans hH3)
    have he : resolventSum (1/20000 : ℝ) V - resolventSum (1/20000 : ℝ) U =
        resolvent 2 V*Z₂*resolvent 2 V + resolvent 3 V*Z₃*resolvent 3 V -
          (1/20000 : ℝ) • (resolvent 4 V*Z₄*resolvent 4 V) := by
      rw [← h₂, ← h₃, ← h₄]
      dsimp [resolventSum]
      module
    rwa [he]

end D5.S3.Quantum.Matrix.CfmEndpointPositivity

end

end

section

noncomputable section
open _root_.Matrix
open scoped MatrixOrder ComplexOrder

namespace D5.S3.Quantum.Matrix.CfmMonotonicityCertificate

def scalarFunction (t : ℝ) : ℝ :=
  (t + 1) / (t + 3) + (t + 1) / (2 * t + 4) -
    (1 / 20000 : ℝ) * ((t + 1) / (3 * t + 5))

def rationalFunction {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  (A + 1) * (A + 3)⁻¹ + (A + 1) * ((2 : ℝ) • A + 4)⁻¹ -
    (1 / 20000 : ℝ) • ((A + 1) * ((3 : ℝ) • A + 5)⁻¹)

def lowerMatrix : Matrix (Fin 3) (Fin 3) ℂ := diagonal ![1 / 3, 1, 3]

def upperMatrix : Matrix (Fin 3) (Fin 3) ℂ :=
  (1 / 25 : ℝ) • !![11, 4, 8; 4, 31, 12; 8, 12, 99]

def testVector : Fin 3 → ℂ := ![-35, 48, -15]

def quadraticReadout (X : Matrix (Fin 3) (Fin 3) ℂ) : ℝ :=
  (star testVector ⬝ᵥ (X *ᵥ testVector)).re

private theorem cfc_rational_term {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.PosDef) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 < b) :
    cfc (fun t : ℝ => (t + 1) / (a * t + b)) A =
      (A + 1) * (a • A + b • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹ := by
  have hs : (spectrum ℝ A).Finite := by
    rw [hA.isHermitian.spectrum_real_eq_range_eigenvalues]
    exact Set.finite_range _
  have hc (g : ℝ → ℝ) : ContinuousOn g (spectrum ℝ A) := hs.continuousOn _
  have hn : ∀ x ∈ spectrum ℝ A, a * x + b ≠ 0 := by
    intro x hx
    exact ne_of_gt (add_pos_of_nonneg_of_pos
      (mul_nonneg ha (spectrum_nonneg_of_nonneg hA.posSemidef.nonneg hx)) hb)
  rw [cfc_map_div (p := IsSelfAdjoint) (fun t : ℝ => t + 1)
      (fun t : ℝ => a * t + b) A hn (hc _) (hc _) hA.isHermitian.isSelfAdjoint,
    cfc_add_const (p := IsSelfAdjoint) 1 (fun t : ℝ => t) A (hc _) hA.isHermitian.isSelfAdjoint,
    cfc_id' (p := IsSelfAdjoint) ℝ A hA.isHermitian.isSelfAdjoint,
    cfc_add_const (p := IsSelfAdjoint) b (fun t : ℝ => a * t) A (hc _) hA.isHermitian.isSelfAdjoint,
    cfc_const_mul_id (p := IsSelfAdjoint) a A hA.isHermitian.isSelfAdjoint,
    ← Matrix.nonsing_inv_eq_ringInverse]
  simp only [map_one, Algebra.algebraMap_eq_smul_one]

theorem cfc_rationalFunction {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.PosDef) : cfc scalarFunction A = rationalFunction A := by
  have hs : (spectrum ℝ A).Finite := by
    rw [hA.isHermitian.spectrum_real_eq_range_eigenvalues]
    exact Set.finite_range _
  have hc (g : ℝ → ℝ) : ContinuousOn g (spectrum ℝ A) := hs.continuousOn _
  unfold scalarFunction
  rw [cfc_sub _ _ A (hc _) (hc _), cfc_add A _ _ (hc _) (hc _),
    cfc_const_mul _ _ A (hc _)]
  rw [show (fun t : ℝ => (t + 1) / (t + 3)) =
      (fun t : ℝ => (t + 1) / (1 * t + 3)) by ext; simp]
  rw [cfc_rational_term hA 1 3 (by norm_num) (by norm_num),
    cfc_rational_term hA 2 4 (by norm_num) (by norm_num),
    cfc_rational_term hA 3 5 (by norm_num) (by norm_num)]
  simp only [rationalFunction, one_smul, ← Algebra.algebraMap_eq_smul_one, map_ofNat]

end D5.S3.Quantum.Matrix.CfmMonotonicityCertificate

end

end

section

noncomputable section
open _root_.Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace D5.S3.Quantum.Matrix.CzerwinskaFrancoMerinoCounterexample

open RadialConvexity CayleyResolvent CfmRadialDerivative
open CfmEndpointPositivity CfmMonotonicityCertificate

def conjecture : Prop := ∀ (n : ℕ), 1 ≤ n → ∀ f : ℝ → ℝ,
  RadiallyConvexOrder n f ↔ MatrixMonotoneDegree n f

private def rankVector : Fin 3 → ℂ := ![2, 3, 6]

private theorem rank_increment :
    upperMatrix - lowerMatrix = (2 / 75 : ℝ) • vecMulVec rankVector (star rankVector) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [lowerMatrix, upperMatrix, rankVector, diagonal, vecMulVec, map_ofNat]

private theorem increment_psd : (upperMatrix - lowerMatrix).PosSemidef := by
  rw [rank_increment]
  exact (posSemidef_vecMulVec_self_star rankVector).smul (by norm_num)

private theorem lower_pos : lowerMatrix.PosDef := by
  apply PosDef.diagonal
  intro i
  fin_cases i <;> norm_num

private theorem upper_pos : upperMatrix.PosDef := by
  have h := lower_pos.add_posSemidef increment_psd
  simpa only [add_sub_cancel] using h

private theorem inv_lower_1 : (lowerMatrix + 3)⁻¹ =
    (!![3 / 10, 0, 0; 0, 1 / 4, 0; 0, 0, 1 / 6] : Matrix (Fin 3) (Fin 3) ℂ) := by
  apply Matrix.inv_eq_left_inv
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [lowerMatrix, Matrix.mul_apply, Fin.sum_univ_succ, diagonal, Matrix.ofNat_apply, Matrix.one_apply] <;>
    norm_num

private theorem inv_lower_2 : ((2 : ℝ) • lowerMatrix + 4)⁻¹ =
    (!![3 / 14, 0, 0; 0, 1 / 6, 0; 0, 0, 1 / 10] : Matrix (Fin 3) (Fin 3) ℂ) := by
  apply Matrix.inv_eq_left_inv
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [lowerMatrix, Matrix.mul_apply, Fin.sum_univ_succ, diagonal, Matrix.ofNat_apply, Matrix.one_apply] <;>
    norm_num

private theorem inv_lower_3 : ((3 : ℝ) • lowerMatrix + 5)⁻¹ =
    (!![1 / 6, 0, 0; 0, 1 / 8, 0; 0, 0, 1 / 14] : Matrix (Fin 3) (Fin 3) ℂ) := by
  apply Matrix.inv_eq_left_inv
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [lowerMatrix, Matrix.mul_apply, Fin.sum_univ_succ, diagonal, Matrix.ofNat_apply, Matrix.one_apply] <;>
    norm_num

private theorem inv_upper_1 : (upperMatrix + 3)⁻¹ =
    (!![183 / 626, -3 / 313, -4 / 313; -3 / 313, 149 / 626, -5 / 313;
      -4 / 313, -5 / 313, 91 / 626] : Matrix (Fin 3) (Fin 3) ℂ) := by
  apply Matrix.inv_eq_left_inv
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [upperMatrix, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.ofNat_apply, Matrix.one_apply] <;>
    norm_num

private theorem inv_upper_2 : ((2 : ℝ) • upperMatrix + 4)⁻¹ =
    (!![477 / 2306, -10 / 1153, -12 / 1153; -10 / 1153, 361 / 2306, -14 / 1153;
      -12 / 1153, -14 / 1153, 197 / 2306] : Matrix (Fin 3) (Fin 3) ℂ) := by
  apply Matrix.inv_eq_left_inv
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [upperMatrix, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.ofNat_apply, Matrix.one_apply] <;>
    norm_num

private theorem inv_upper_3 : ((3 : ℝ) • upperMatrix + 5)⁻¹ =
    (!![907 / 5666, -21 / 2833, -24 / 2833; -21 / 2833, 661 / 5666, -27 / 2833;
      -24 / 2833, -27 / 2833, 343 / 5666] : Matrix (Fin 3) (Fin 3) ℂ) := by
  apply Matrix.inv_eq_left_inv
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [upperMatrix, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.ofNat_apply, Matrix.one_apply] <;>
    norm_num

private theorem quadratic_certificate :
    quadraticReadout (rationalFunction upperMatrix - rationalFunction lowerMatrix) =
      -(2 / 111549375 : ℝ) := by
  unfold quadraticReadout rationalFunction
  rw [inv_lower_1, inv_lower_2, inv_lower_3, inv_upper_1, inv_upper_2, inv_upper_3]
  simp [testVector, lowerMatrix, upperMatrix, Matrix.mul_apply, Matrix.mulVec,
    dotProduct, Fin.sum_univ_succ, diagonal, Matrix.ofNat_apply, Matrix.one_apply]
  norm_num

private theorem positive_diagonal_certificate :
    0 < ((rationalFunction upperMatrix - rationalFunction lowerMatrix) 0 0).re := by
  unfold rationalFunction
  rw [inv_lower_1, inv_lower_2, inv_lower_3, inv_upper_1, inv_upper_2, inv_upper_3]
  simp [testVector, lowerMatrix, upperMatrix, Matrix.mul_apply, Fin.sum_univ_succ, diagonal, Matrix.ofNat_apply, Matrix.one_apply]
  norm_num

theorem finite_certificate :
    lowerMatrix.PosDef ∧ upperMatrix.PosDef ∧ lowerMatrix ≤ upperMatrix ∧
    quadraticReadout (rationalFunction upperMatrix - rationalFunction lowerMatrix) =
      -(2 / 111549375 : ℝ) ∧
    0 < ((rationalFunction upperMatrix - rationalFunction lowerMatrix) 0 0).re := by
  exact ⟨lower_pos, upper_pos, increment_psd, quadratic_certificate,
    positive_diagonal_certificate⟩

theorem not_matrix_monotone : ¬ RadialConvexity.MatrixMonotoneDegree 3 scalarFunction := by
  rintro (hinc | hdec)
  · rcases finite_certificate with ⟨hA, hB, hle, hq, _⟩
    have hp := Matrix.le_iff.mp (hinc lowerMatrix upperMatrix hA hB hle)
    change (cfc scalarFunction upperMatrix - cfc scalarFunction lowerMatrix).PosSemidef at hp
    rw [cfc_rationalFunction hA, cfc_rationalFunction hB] at hp
    have hn := hp.re_dotProduct_nonneg testVector
    change 0 ≤ quadraticReadout (rationalFunction upperMatrix - rationalFunction lowerMatrix) at hn
    rw [hq] at hn
    norm_num at hn
  · rcases finite_certificate with ⟨hA, hB, hle, _, hd⟩
    have hp := Matrix.le_iff.mp (hdec lowerMatrix upperMatrix hA hB hle)
    change (cfc scalarFunction lowerMatrix - cfc scalarFunction upperMatrix).PosSemidef at hp
    rw [cfc_rationalFunction hA, cfc_rationalFunction hB] at hp
    have hn := (Complex.nonneg_iff.mp (hp.diag_nonneg (i := 0))).1
    simp only [Matrix.sub_apply, Complex.sub_re] at hn hd
    linarith

private theorem cayley_functional_calculus {n : ℕ} (A : Mat n) (hA : A.PosDef) :
    matFun scalarFunction A = resolventSum (1/20000 : ℝ) (cayley A) := by
  rw [matFun, cfc_rationalFunction hA]
  dsimp only [resolventSum]
  rw [cayley_resolvent 2 (by norm_num) A hA,
    cayley_resolvent 3 (by norm_num) A hA,
    cayley_resolvent 4 (by norm_num) A hA]
  norm_num [rationalFunction]
  simp only [← Algebra.algebraMap_eq_smul_one, map_ofNat]

private theorem radial_counterexample : RadiallyConvexOrder 3 scalarFunction := by
  intro A C B hA hC hB hAC hCB
  have ha := cayley_transport A hA
  have hc := cayley_transport C hC
  have hb := cayley_transport B hB
  have h := radial_of_endpoint_positive (1/20000 : ℝ)
    (fun U hU V hV hUV => endpoint_derivatives_positive U V hU hV hUV)
    (show cayley A ∈ cayleyDomain 3 from ⟨ha.1,ha.2.1⟩)
    (show cayley C ∈ cayleyDomain 3 from ⟨hc.1,hc.2.1⟩)
    (show cayley B ∈ cayleyDomain 3 from ⟨hb.1,hb.2.1⟩)
    (ha.2.2 C hC hAC) (hc.2.2 B hB hCB)
  rwa [cayley_functional_calculus A hA, cayley_functional_calculus C hC,
    cayley_functional_calculus B hB]

theorem result : ¬ conjecture := by
  intro h
  exact not_matrix_monotone ((h 3 (by norm_num) scalarFunction).mp radial_counterexample)

end D5.S3.Quantum.Matrix.CzerwinskaFrancoMerinoCounterexample

end

end

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_17393.main := by
  intro h
  apply D5.S3.Quantum.Matrix.CzerwinskaFrancoMerinoCounterexample.result
  intro n hn f
  exact h n hn f
