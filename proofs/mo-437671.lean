import OMAStatements.S_mo_437671
import Mathlib

namespace OMA.P_mo_437671

open Real OMA.S_mo_437671

lemma int_abs_cos : ∫ x in (0 : ℝ)..2 * π, |cos x| = 4 := by
  have hc : Continuous fun x => |cos x| := continuous_abs.comp continuous_cos
  have hi : ∀ a b : ℝ, IntervalIntegrable (fun x => |cos x|) MeasureTheory.volume a b :=
    fun a b => hc.intervalIntegrable a b
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 (π / 2)) (hi (π / 2) (2 * π)),
    ← intervalIntegral.integral_add_adjacent_intervals (hi (π / 2) (3 * π / 2))
      (hi (3 * π / 2) (2 * π))]
  have h1 : ∫ x in (0 : ℝ)..π / 2, |cos x| = ∫ x in (0 : ℝ)..π / 2, cos x := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le (by positivity)] at hx
    exact abs_of_nonneg (cos_nonneg_of_mem_Icc ⟨by linarith [hx.1, pi_pos], hx.2⟩)
  have h2 : ∫ x in (π / 2)..3 * π / 2, |cos x| = ∫ x in (π / 2)..3 * π / 2, -cos x := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le (by linarith [pi_pos])] at hx
    exact abs_of_nonpos (cos_nonpos_of_pi_div_two_le_of_le hx.1 (by linarith [hx.2]))
  have h3 : ∫ x in (3 * π / 2)..2 * π, |cos x| = ∫ x in (3 * π / 2)..2 * π, cos x := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le (by linarith [pi_pos])] at hx
    have : cos x = cos (x - 2 * π) := by rw [cos_sub_two_pi]
    show |cos x| = cos x
    rw [this]
    have hmem : x - 2 * π ∈ Set.Icc (-(π / 2)) (π / 2) :=
      ⟨by linarith [hx.1], by linarith [hx.2, pi_pos]⟩
    exact abs_of_nonneg (cos_nonneg_of_mem_Icc hmem)
  rw [h1, h2, h3, intervalIntegral.integral_neg, integral_cos, integral_cos, integral_cos]
  have e1 : sin (3 * π / 2) = -1 := by
    have : 3 * π / 2 = π / 2 + π := by ring
    rw [this, sin_add_pi, sin_pi_div_two]
  rw [e1, sin_pi_div_two, sin_zero, sin_two_pi]
  ring

lemma int_cos_sq : ∫ x in (0 : ℝ)..2 * π, cos x ^ 2 = π := by
  rw [integral_cos_sq]
  simp

lemma l2_cos : l2Norm cos = Real.sqrt (1 / 2) := by
  unfold l2Norm
  rw [int_cos_sq]
  congr 1
  field_simp

lemma bound_of_admissible (g : ℝ → ℝ) (hg : InC2pi g) (hconv : ∀ x, conv cos g x = 0) :
    π / 4 ≤ supNorm (fun x => cos x + g x) := by
  have hcont : Continuous fun x => |cos x + g x| :=
    continuous_abs.comp (continuous_cos.add hg.1)
  have hper : Function.Periodic (fun x => |cos x + g x|) (2 * π) := by
    intro x
    simp only [cos_add_two_pi, hg.2 x]
  have hbdd : BddAbove (Set.range fun x => |cos x + g x|) :=
    (hper.compact_of_continuous (by positivity) hcont).isBounded.bddAbove
  set M := supNorm (fun x => cos x + g x) with hM
  have hle : ∀ x, |cos x + g x| ≤ M := fun x => le_ciSup hbdd x
  have hgc : ∫ y in (0 : ℝ)..2 * π, cos y * g y = 0 := by
    have := hconv 0
    unfold conv at this
    simpa [cos_neg] using this
  have hcg : Continuous fun y => cos y * g y := continuous_cos.mul hg.1
  have hsplit : ∫ y in (0 : ℝ)..2 * π, (cos y + g y) * cos y = π := by
    have : (fun y => (cos y + g y) * cos y) = fun y => cos y ^ 2 + cos y * g y := by
      funext y; ring
    rw [this, intervalIntegral.integral_add ((by fun_prop : Continuous fun y => cos y ^ 2).intervalIntegrable _ _)
      (hcg.intervalIntegrable _ _), int_cos_sq, hgc, add_zero]
  have hmono : ∫ y in (0 : ℝ)..2 * π, (cos y + g y) * cos y ≤
      ∫ y in (0 : ℝ)..2 * π, M * |cos y| := by
    apply intervalIntegral.integral_mono_on (by positivity)
    · exact ((continuous_cos.add hg.1).mul continuous_cos).intervalIntegrable _ _
    · exact (continuous_const.mul (continuous_abs.comp continuous_cos)).intervalIntegrable _ _
    · intro y _
      calc (cos y + g y) * cos y ≤ |(cos y + g y) * cos y| := le_abs_self _
        _ = |cos y + g y| * |cos y| := abs_mul _ _
        _ ≤ M * |cos y| := mul_le_mul_of_nonneg_right (hle y) (abs_nonneg _)
  rw [hsplit, intervalIntegral.integral_const_mul, int_abs_cos] at hmono
  linarith

end OMA.P_mo_437671

open Real OMA.S_mo_437671 OMA.P_mo_437671 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_437671.main) := by
  intro h
  have hcos : InC2pi cos := ⟨continuous_cos, cos_periodic⟩
  have key := h cos hcos
  rw [l2_cos] at key
  have hne : ({r : ℝ | ∃ g : ℝ → ℝ, InC2pi g ∧ (∀ x : ℝ, conv cos g x = 0) ∧
      r = supNorm (fun x => cos x + g x)}).Nonempty := by
    refine ⟨supNorm (fun x => cos x + (fun _ => (0 : ℝ)) x), fun _ => 0,
      ⟨continuous_const, fun _ => rfl⟩, ?_, rfl⟩
    intro x
    simp [conv]
  have hlb : π / 4 ≤ sInf {r : ℝ | ∃ g : ℝ → ℝ, InC2pi g ∧ (∀ x : ℝ, conv cos g x = 0) ∧
      r = supNorm (fun x => cos x + g x)} := by
    apply le_csInf hne
    rintro r ⟨g, hg, hc, rfl⟩
    exact bound_of_admissible g hg hc
  rw [← key] at hlb
  have hlt : Real.sqrt (1 / 2) < π / 4 := by
    rw [Real.sqrt_lt' (by positivity)]
    nlinarith [pi_gt_three]
  linarith
