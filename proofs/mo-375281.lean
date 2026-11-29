import OMAStatements.S_mo_375281
import Mathlib

-- Take N = 1 and L x = ‖x‖² / 2, whose gradient is x. Every z lies on the trajectory
-- t ↦ e^(-t) z, which tends to 0. A continuous conserved F therefore satisfies
-- F z = F 0 for every z, so it is constant.

open Filter Topology

namespace OMA.P375281

abbrev E := EuclideanSpace ℝ (Fin 1)

noncomputable def L : E → ℝ := fun x => (1 / 2 : ℝ) * ‖x‖ ^ 2

theorem grad (x : E) : gradient L x = x := by
  apply HasGradientAt.gradient
  rw [hasGradientAt_iff_hasFDerivAt]
  have h : HasFDerivAt L ((1 / 2 : ℝ) • (2 • innerSL ℝ x)) x :=
    ((hasStrictFDerivAt_norm_sq x).hasFDerivAt).const_mul (1 / 2 : ℝ)
  have e : InnerProductSpace.toDual ℝ E x = (1 / 2 : ℝ) • (2 • innerSL ℝ x) := by
    ext v
    simp only [InnerProductSpace.toDual_apply_apply, ContinuousLinearMap.smul_apply,
      innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul]
    ring
  rw [e]
  exact h

theorem contDiff_L : ContDiff ℝ 1 L :=
  contDiff_const.mul (contDiff_norm_sq ℝ)

theorem traj (z : E) (t : ℝ) :
    HasDerivAt (fun t => Real.exp (-t) • z) (-(gradient L (Real.exp (-t) • z))) t := by
  rw [grad]
  have h : HasDerivAt (fun t => Real.exp (-t) • z) ((Real.exp (-t) * -1) • z) t :=
    ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)).smul_const z
  exact h.congr_deriv (by rw [mul_neg_one, neg_smul])

end OMA.P375281

open OMA.P375281 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_375281.main) := by
  intro h
  obtain ⟨F, hF, ⟨x, y, hxy⟩, hcons⟩ := h 1 le_rfl L contDiff_L
  have key : ∀ z : E, F z = F 0 := by
    intro z
    have hc := hcons (fun t => Real.exp (-t) • z) (traj z)
    have hT : Tendsto (fun t : ℝ => F (Real.exp (-t) • z)) atTop (𝓝 (F 0)) := by
      have h0 : Tendsto (fun t : ℝ => Real.exp (-t) • z) atTop (𝓝 ((0 : ℝ) • z)) :=
        Real.tendsto_exp_neg_atTop_nhds_zero.smul_const z
      rw [zero_smul] at h0
      exact (hF.tendsto 0).comp h0
    have hT' : Tendsto (fun t : ℝ => F (Real.exp (-t) • z)) atTop (𝓝 (F z)) := by
      refine tendsto_const_nhds.congr fun t => ?_
      have := hc 0 t
      simpa using this
    exact tendsto_nhds_unique hT' hT
  exact hxy ((key x).trans (key y).symm)
