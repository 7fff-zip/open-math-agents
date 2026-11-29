import OMAReductions.R_Erdos142_erdos_142_variants_lower_R22_H1_R1
import Mathlib

/-!
# exp(-c t^(1+η)) is little-o of exp(-t)

Step H2 of reduction R22.H1.R1 of Erdős 142 (reduction by @bennybuoy): for c, η > 0,
exp(-c t^(1+η)) = o(exp(-t)) as t → ∞. Elementary calculus.

Proof. The quotient is exp(t - c t^(1+η)). Once t^η ≥ 2/c we have c t^(1+η) ≥ 2t, so the
exponent is at most -t, which tends to -∞.
-/

namespace OMAExpLittleO

/-- exp(-c t^(1+η)) = o(exp(-t)): the exponent t - c t^(1+η) is at most -t once c t^η ≥ 2. -/
theorem lo (c η : ℝ) (hc : 0 < c) (hη : 0 < η) :
    (fun t : ℝ => Real.exp (-c * t ^ (1 + η))) =o[Filter.atTop] (fun t => Real.exp (-t)) := by
  rw [Asymptotics.isLittleO_iff_tendsto (fun t h => absurd h (Real.exp_pos _).ne')]
  have hev : ∀ᶠ t : ℝ in Filter.atTop, t - c * t ^ (1 + η) ≤ -t := by
    filter_upwards [(tendsto_rpow_atTop hη).eventually_ge_atTop (2 / c),
      Filter.eventually_gt_atTop 0] with t h1 h0
    have h2 : 2 ≤ c * t ^ η := by
      have h := (div_le_iff₀ hc).mp h1
      linarith
    have h3 : t ^ (1 + η) = t * t ^ η := by
      rw [Real.rpow_add h0, Real.rpow_one]
    rw [h3]
    nlinarith [mul_le_mul_of_nonneg_left h2 h0.le]
  have hlim : Filter.Tendsto (fun t : ℝ => t - c * t ^ (1 + η)) Filter.atTop Filter.atBot :=
    Filter.tendsto_atBot_mono' _ hev Filter.tendsto_neg_atTop_atBot
  have h := Real.tendsto_exp_atBot.comp hlim
  refine h.congr (fun t => ?_)
  show Real.exp (t - c * t ^ (1 + η)) = Real.exp (-c * t ^ (1 + η)) / Real.exp (-t)
  rw [← Real.exp_sub]
  congr 1
  ring

end OMAExpLittleO

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R22_H1_R1.H2 :=
  fun c η hc hη => OMAExpLittleO.lo c η hc hη
