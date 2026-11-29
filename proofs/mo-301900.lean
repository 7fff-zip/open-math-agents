import OMAStatements.S_mo_301900
import Mathlib

/-!
Counterexample: on `U = ℂ \ {0}` (real dimension 2) take the linear vector fields
`X z = a z` and `Y z = b z` with `a = (1 + i)/2`, `b = (i - 1)/2`. They commute, they are
linearly independent over the reals at every `z ≠ 0` (since `a / b = -i` is not real), their
flows are `z ↦ exp (a t) z` and `z ↦ exp (b t) z`, and `exp (2π a) exp (2π b) = exp (2π i) = 1`,
but `exp (2π a) = -exp π ≠ 1`.
-/

open scoped ContDiff

namespace OMA.P_mo_301900

noncomputable def fl (a : ℂ) (t : ℝ) (z : ℂ) : ℂ := Complex.exp (a * t) * z

lemma hd (a : ℂ) (t : ℝ) (z : ℂ) :
    HasDerivAt (fun s : ℝ => fl a s z) (a * fl a t z) t := by
  unfold fl
  have h1 : HasDerivAt (fun s : ℝ => a * (s : ℂ)) (a * 1) t := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul a
  have h2 := (h1.cexp).mul_const z
  exact h2.congr_deriv (by ring)

lemma isFlow (a : ℂ) : OMA.S_mo_301900.IsFlow {z : ℂ | z ≠ 0} (fun z => a * z) (fl a) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p _; simp [fl]
  · intro t p hp; simp only [Set.mem_ofPred_eq, fl] at *
    exact mul_ne_zero (Complex.exp_ne_zero _) hp
  · intro t p _; exact hd a t p

lemma lin (a : ℂ) :
    (fun z : ℂ => a * z) = ⇑((ContinuousLinearMap.lsmul ℝ ℂ a : ℂ →L[ℝ] ℂ)) := by
  ext z; simp

end OMA.P_mo_301900

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_301900.main) := by
  intro h
  set a : ℂ := (1 + Complex.I) / 2
  set b : ℂ := (Complex.I - 1) / 2
  have := h ℂ {z : ℂ | z ≠ 0} (fun z => a * z) (fun z => b * z)
    (OMA.P_mo_301900.fl a) (OMA.P_mo_301900.fl b) (2 * Real.pi)
    (isOpen_ne) ?_ ?_ ?_ ?_ (OMA.P_mo_301900.isFlow a) (OMA.P_mo_301900.isFlow b)
    (by positivity) ?_
  · have h1 := this.1 1 one_ne_zero
    simp only [OMA.P_mo_301900.fl, a, mul_one] at h1
    have h2 := congrArg (fun w => ‖w‖) h1
    simp only [Complex.norm_exp, norm_one] at h2
    have h3 : ((1 + Complex.I) / 2 * ((2 * Real.pi : ℝ) : ℂ)).re = Real.pi := by
      simp [Complex.mul_re]
    rw [h3, Real.exp_eq_one_iff] at h2
    exact Real.pi_ne_zero h2
  · rw [OMA.P_mo_301900.lin]; exact (ContinuousLinearMap.contDiff _).contDiffOn
  · rw [OMA.P_mo_301900.lin]; exact (ContinuousLinearMap.contDiff _).contDiffOn
  · intro p hp
    rw [LinearIndependent.pair_iff]
    intro s t hst
    have hp' : p ≠ 0 := hp
    simp only [Complex.real_smul] at hst
    have h4 : ((s : ℂ) * a + t * b) * p = 0 := by rw [← hst]; ring
    have h5 : (s : ℂ) * a + t * b = 0 := (mul_eq_zero.mp h4).resolve_right hp'
    have hre := congrArg Complex.re h5
    have him := congrArg Complex.im h5
    simp [a, b, Complex.mul_re, Complex.mul_im] at hre him
    constructor <;> linarith
  · intro p _
    simp only [VectorField.lieBracket, OMA.P_mo_301900.lin]
    simp only [ContinuousLinearMap.fderiv]
    simp; ring
  · intro p _
    simp only [OMA.P_mo_301900.fl, a, b]
    rw [← mul_assoc, ← Complex.exp_add]
    have : (1 + Complex.I) / 2 * ((2 * Real.pi : ℝ) : ℂ)
        + (Complex.I - 1) / 2 * ((2 * Real.pi : ℝ) : ℂ) = 2 * Real.pi * Complex.I := by
      push_cast; ring
    rw [this, Complex.exp_two_pi_mul_I, one_mul]
