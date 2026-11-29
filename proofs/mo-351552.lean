import OMAStatements.S_mo_351552
import Mathlib

open Filter

namespace OMA.P_mo_351552

open OMA.S_mo_351552

private theorem main : ∀ (d : ℕ) (F : E d → E d) (root start : E d)
    (A : E d ≃L[ℝ] E d) (r q : ℝ),
    0 ≤ r → 0 ≤ q → q < 1 → F root = 0 → start ∈ Metric.closedBall root r →
    HasFDerivAt F A.toContinuousLinearMap start →
    (∀ x ∈ Metric.closedBall root r, DifferentiableAt ℝ F x ∧
      ‖ContinuousLinearMap.id ℝ (E d) - A.symm.toContinuousLinearMap.comp (fderiv ℝ F x)‖ ≤ q) →
    let step := fun x : E d ↦ x - A.symm (F x)
    (∀ n : ℕ, dist (step^[n] start) root ≤ q ^ n * dist start root) ∧
      Tendsto (fun n : ℕ ↦ step^[n] start) atTop (nhds root) := by
  intro d F root start A r q hr hq hq1 hroot hstart _ hD
  let step := fun x : E d ↦ x - A.symm (F x)
  have hfixed : step root = root := by simp [step, hroot]
  have hrmem : root ∈ Metric.closedBall root r := by simp [hr]
  have hstep (x : E d) (hx : x ∈ Metric.closedBall root r) :
      dist (step x) root ≤ q * dist x root := by
    have hder (y : E d) (hy : y ∈ Metric.closedBall root r) :
        HasFDerivWithinAt step
          (ContinuousLinearMap.id ℝ (E d) - A.symm.toContinuousLinearMap.comp (fderiv ℝ F y))
          (Metric.closedBall root r) y :=
      ((hasFDerivAt_id y).sub (A.symm.toContinuousLinearMap.hasFDerivAt.comp y
        (hD y hy).1.hasFDerivAt)).hasFDerivWithinAt
    simpa only [hfixed, dist_eq_norm] using
      (convex_closedBall root r).norm_image_sub_le_of_norm_hasFDerivWithin_le
        hder (fun y hy ↦ (hD y hy).2) hrmem hx
  have hiter (n : ℕ) : step^[n] start ∈ Metric.closedBall root r ∧
      dist (step^[n] start) root ≤ q ^ n * dist start root := by
    induction n with
    | zero => simpa using hstart
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      have h := hstep _ ih.1
      refine ⟨Metric.mem_closedBall.mpr ?_, ?_⟩
      · exact h.trans ((mul_le_of_le_one_left dist_nonneg hq1.le).trans
          (Metric.mem_closedBall.mp ih.1))
      · rw [pow_succ']
        exact h.trans (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left ih.2 hq)
  have hn (n : ℕ) := (hiter n).2
  refine ⟨hn, tendsto_iff_dist_tendsto_zero.mpr ?_⟩
  apply squeeze_zero (fun _ ↦ dist_nonneg) hn
  simpa only [zero_mul] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one hq hq1).mul_const (dist start root)

end OMA.P_mo_351552

theorem OMA.solution : type_of% @OMA.S_mo_351552.main := OMA.P_mo_351552.main
