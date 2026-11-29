import OMAReductions.R_wp_banach_s_problem_is_there_an_ergodic_system_with_simple_lebesgue_spectrum_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
import Mathlib

/-! The `L^2` distance of two linear combinations is at most the coefficient `l^1` norm times
a common bound on the distances of the summands (triangle inequality for `eLpNorm`). -/

namespace WpbH2

open MeasureTheory

abbrev Tt := UnitAddCircle × UnitAddCircle × UnitAddCircle

noncomputable abbrev nu : Measure Tt :=
  (AddCircle.haarAddCircle (T := (1 : ℝ))).prod
    (AddCircle.haarAddCircle.prod AddCircle.haarAddCircle)

theorem sqrt_eq {k : Tt → ℂ} (hk : Continuous k) :
    Real.sqrt (∫ x, ‖k x‖ ^ 2 ∂nu) = (eLpNorm k 2 nu).toReal := by
  have hm := OMA.R_wp_banach_s_problem_is_there_an_ergodic_system_with_simple_lebesgue_spectrum_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.continuous_triple_memLp hk
  rw [← OMA.R_wp_banach_s_problem_is_there_an_ergodic_system_with_simple_lebesgue_spectrum_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.norm_toLp_sq hm, Real.sqrt_sq (norm_nonneg _), Lp.norm_toLp]

theorem bound (n : ℕ) (f g : Fin n → Tt → ℂ) (b : Fin n → ℂ) (r : ℝ)
    (hf : ∀ i, Continuous (f i)) (hg : ∀ i, Continuous (g i))
    (hD : ∀ i, Real.sqrt (∫ x, ‖f i x - g i x‖ ^ 2 ∂nu) ≤ r) :
    Real.sqrt (∫ x, ‖(∑ i, b i * f i x) - (∑ i, b i * g i x)‖ ^ 2 ∂nu) ≤ (∑ i, ‖b i‖) * r := by
  have hfun : (fun x => (∑ i, b i * f i x) - (∑ i, b i * g i x)) =
      ∑ i, (fun x => b i * (f i x - g i x)) := by
    funext x
    simp only [Finset.sum_apply, mul_sub, Finset.sum_sub_distrib]
  have hcont : Continuous (fun x => (∑ i, b i * f i x) - (∑ i, b i * g i x)) := by fun_prop
  rw [sqrt_eq hcont]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hr : 0 ≤ r := (Real.sqrt_nonneg _).trans (hD ⟨0, hn⟩)
  have hi : ∀ i, eLpNorm (fun x => f i x - g i x) 2 nu ≤ ENNReal.ofReal r := by
    intro i
    have hc : Continuous (fun x => f i x - g i x) := (hf i).sub (hg i)
    have h1 := hD i
    rw [sqrt_eq hc] at h1
    have hfin : eLpNorm (fun x => f i x - g i x) 2 nu ≠ ⊤ :=
      (OMA.R_wp_banach_s_problem_is_there_an_ergodic_system_with_simple_lebesgue_spectrum_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.continuous_triple_memLp hc).eLpNorm_ne_top
    rw [← ENNReal.ofReal_toReal hfin]
    exact ENNReal.ofReal_le_ofReal h1
  have hsum : eLpNorm (fun x => (∑ i, b i * f i x) - (∑ i, b i * g i x)) 2 nu ≤
      ENNReal.ofReal ((∑ i, ‖b i‖) * r) := by
    rw [hfun]
    calc eLpNorm (∑ i, (fun x => b i * (f i x - g i x))) 2 nu
        ≤ ∑ i, eLpNorm (fun x => b i * (f i x - g i x)) 2 nu :=
          eLpNorm_sum_le (fun i _ => (((hf i).sub (hg i)).const_mul (b i)).aestronglyMeasurable)
            (by norm_num)
      _ = ∑ i, ‖b i‖ₑ * eLpNorm (fun x => f i x - g i x) 2 nu := by
          refine Finset.sum_congr rfl fun i _ => ?_
          exact eLpNorm_const_smul (b i) (fun x => f i x - g i x) 2 nu
      _ ≤ ∑ i, ‖b i‖ₑ * ENNReal.ofReal r :=
          Finset.sum_le_sum fun i _ => mul_le_mul_right (hi i) _
      _ = ENNReal.ofReal ((∑ i, ‖b i‖) * r) := by
          rw [← Finset.sum_mul, ENNReal.ofReal_mul (Finset.sum_nonneg fun i _ => norm_nonneg _),
            ENNReal.ofReal_sum_of_nonneg (fun i _ => norm_nonneg _)]
          simp
  exact ENNReal.toReal_le_of_le_ofReal
    (mul_nonneg (Finset.sum_nonneg fun i _ => norm_nonneg _) hr) hsum

end WpbH2

theorem OMA.solution : OMA.R_wp_banach_s_problem_is_there_an_ergodic_system_with_simple_lebesgue_spectrum_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro n f g b r hf hg hD
  exact WpbH2.bound n f g b r hf hg hD
