import OMAStatements.S_mo_160837
import Mathlib

namespace OMA.P160837

open OMA.S_mo_160837
open MeasureTheory


theorem main : ∀ (μ : Measure (ℝ × ℝ)) [IsFiniteMeasure μ] (n : ℕ) (a : Fin n → ℝ × ℝ)
    (r : ℝ), (∀ᵐ x ∂μ, ∃ i, dist x (a i) < r) →
    (∀ i, 0 ≤ weight μ a r i) ∧ (∑ i, weight μ a r i) = μ.real Set.univ ∧
    ∀ (g : ℝ × ℝ → ℝ) (L : ℝ), 0 ≤ L → Integrable g μ →
      (∀ᵐ x ∂μ, ∀ i, |g x - g (a i)| ≤ L * dist x (a i)) →
      |(∫ x, g x ∂μ) - ∑ i, weight μ a r i * g (a i)| ≤ L * r * μ.real Set.univ := by
  intro μ _ n a r cover
  have pos (x i) : 0 ≤ tent r x (a i) := le_max_left _ _
  have leSum (x i) : tent r x (a i) ≤ ∑ j, tent r x (a j) :=
    Finset.single_le_sum (fun j _ => pos x j) (Finset.mem_univ i)
  have hn (i x) : 0 ≤ shape a r i x := div_nonneg (pos _ _) (Finset.sum_nonneg fun j _ => pos _ _)
  have hi (i) : Integrable (shape a r i) μ := by
    apply Integrable.of_bound (C := 1)
    · unfold shape tent
      apply Measurable.aestronglyMeasurable
      fun_prop
    · apply Filter.Eventually.of_forall
      intro x
      rw [Real.norm_eq_abs, abs_of_nonneg (hn _ _)]
      unfold shape
      by_cases h : (∑ j, tent r x (a j)) = 0
      · simp [h]
      · exact (div_le_one (lt_of_le_of_ne (Finset.sum_nonneg fun j _ => pos _ _) (Ne.symm h))).mpr (leSum _ _)
  have partition : ∀ᵐ x ∂μ, ∑ i, shape a r i x = 1 := by
    filter_upwards [cover] with x hx
    obtain ⟨i,hi⟩ := hx
    have hs := lt_of_lt_of_le (lt_of_lt_of_le (sub_pos.mpr hi) (le_max_right 0 _)) (leSum x i)
    simp [shape, ← Finset.sum_div, hs.ne']
  refine ⟨fun i => integral_nonneg (hn i), ?_, ?_⟩
  · unfold weight
    rw [← integral_finsetSum _ (fun i _ => hi i), integral_congr_ae partition, integral_const]
    simp
  intro g L hL hg smooth
  let q := fun x => ∑ i, shape a r i x * g (a i)
  have hqi : Integrable q μ := integrable_finsetSum _ (fun i _ => (hi i).mul_const _)
  have hq : (∫ x, q x ∂μ) = ∑ i, weight μ a r i * g (a i) := by
    unfold q weight
    rw [integral_finsetSum _ (fun i _ => (hi i).mul_const _)]
    simp only [integral_mul_const]
  rw [← hq, ← integral_sub hg hqi, ← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le_const
  filter_upwards [partition, smooth] with x hx hxg
  have hdiff : g x - q x = ∑ i, shape a r i x * (g x - g (a i)) := by
    simp [q, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hx]
  rw [Real.norm_eq_abs, hdiff]
  calc
    _ ≤ _ := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, shape a r i x * (L*r) := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul, abs_of_nonneg (hn _ _)]
      by_cases h : dist x (a i) < r
      · exact mul_le_mul_of_nonneg_left ((hxg i).trans (mul_le_mul_of_nonneg_left h.le hL)) (hn _ _)
      · simp [shape, tent, max_eq_left (sub_nonpos.mpr (le_of_not_gt h))]
    _ = L*r := by rw [← Finset.sum_mul, hx, one_mul]

end OMA.P160837

theorem OMA.solution : type_of% @OMA.S_mo_160837.main := OMA.P160837.main
