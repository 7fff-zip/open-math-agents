import OMAStatements.S_mo_155757
import Mathlib

open OMA.S_mo_155757

open MeasureTheory ProbabilityTheory

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_155757.main) := by
  rintro ⟨L, L', c, hL, hLL, hc, h⟩
  have hpos : 0 < L' := by linarith
  let p : unitInterval := ⟨1 / (2 * L'), by constructor <;> first | positivity | apply (div_le_one (by positivity)).2; linarith⟩
  have hp : 0 < (p : ℝ) := by dsimp [p]; positivity
  have half : L' * (p : ℝ) = 1/2 := by dsimp [p]; field_simp
  let μ := bernoulliMeasure true false p
  let Y (b : Bool) : ℝ := if b then 1 else 0
  have hyp := h Bool μ 1 (fun _ => Y) iIndepFun.of_subsingleton
    (fun _ => measurable_of_countable Y) (by intro i b; cases b <;> norm_num [Y])
  have mean : ∫ b, Y b ∂μ = (p : ℝ) := by simp [μ, integral_bernoulliMeasure, Y]
  simp only [Fin.sum_univ_one, mean] at hyp
  have tail (t : ℝ) (ht : 0 ≤ t) (ht' : t < 1) :
      μ.real {b | t < Y b} = (p : ℝ) := by
    apply bernoulliMeasure_real_apply_of_mem_of_notMem p (Set.to_countable _).measurableSet
    · exact ht'
    · exact not_lt.mpr ht
  rw [tail _ (by positivity) (by linarith), tail _ (by positivity) (by nlinarith [mul_lt_mul_of_pos_right hLL hp])] at hyp
  nlinarith [mul_lt_mul_of_pos_right hc hp]
