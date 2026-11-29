import OMAStatements.S_mo_185800
import Mathlib

namespace OMA.P_mo_185800

open MeasureTheory ProbabilityTheory OMA.S_mo_185800

lemma cdf_dirac' (a x : ℝ) : cdf (Measure.dirac a) x = if a ≤ x then 1 else 0 := by
  rw [cdf_eq_real]
  split_ifs with h
  · simp [measureReal_def, Measure.dirac_apply_of_mem (show a ∈ Set.Iic x from h)]
  · simp [measureReal_def, Measure.dirac_apply' _ measurableSet_Iic, h]

/-- The Levy distance between the point masses at `0` and at `1/4` is at least `1/4`. -/
lemma levy_ge : (1 / 4 : ℝ) ≤ levyDist (Measure.dirac 0) (Measure.dirac (1 / 4)) := by
  unfold levyDist
  apply le_csInf
  · refine ⟨1, one_pos, fun x => ⟨?_, ?_⟩⟩
    · have := cdf_le_one (Measure.dirac (0:ℝ)) (x - 1)
      have := cdf_nonneg (Measure.dirac (1/4:ℝ)) x
      linarith
    · have := cdf_le_one (Measure.dirac (1/4:ℝ)) x
      have := cdf_nonneg (Measure.dirac (0:ℝ)) (x + 1)
      linarith
  · rintro h ⟨hpos, hh⟩
    by_contra hlt
    push Not at hlt
    have := (hh h).1
    rw [cdf_dirac', cdf_dirac'] at this
    simp at this
    rw [if_neg (by linarith)] at this
    linarith

end OMA.P_mo_185800

open MeasureTheory ProbabilityTheory OMA.S_mo_185800 OMA.P_mo_185800 in
/-- Counterexample: `r = 2`, `F` the point mass at `1/4`: `d_L = 1/4 > (1/16)^(2/3)`. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_185800.main) := by
  intro H
  have h := H 2 two_pos (Measure.dirac (1 / 4)) inferInstance (integrable_dirac enorm_lt_top)
  have hm : absMoment 2 (Measure.dirac (1 / 4 : ℝ)) = (1 / 4) ^ (2 : ℝ) := by
    unfold absMoment
    rw [integral_dirac]
    norm_num
  rw [hm, ← Real.rpow_mul (by norm_num)] at h
  have h2 : ((1 : ℝ) / 4) ^ ((2 : ℝ) * (2 / (2 + 1))) < (1 / 4) ^ (1 : ℝ) :=
    Real.rpow_lt_rpow_of_exponent_gt (by norm_num) (by norm_num) (by norm_num)
  have := levy_ge
  rw [Real.rpow_one] at h2
  linarith
