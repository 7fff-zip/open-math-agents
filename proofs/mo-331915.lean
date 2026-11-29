import OMAStatements.S_mo_331915
import Mathlib

open scoped BigOperators

namespace OMA.P_mo_331915

private theorem logMoment (m : ℕ) :
    (∫ x in (0 : ℝ)..1, x ^ m * Real.log x) =
      -1 / ((m + 1 : ℕ) : ℝ) ^ 2 := by
  let d : ℝ := (m + 1 : ℕ)
  have hd : d ≠ 0 := by dsimp [d]; positivity
  let F : ℝ → ℝ := fun x => x ^ (m + 1) * (Real.log x / d - 1 / d ^ 2)
  have hF : Continuous F := by
    have hRewrite : F = (fun x => x ^ m * (x * Real.log x) / d -
        x ^ (m + 1) * (1 / d ^ 2)) := by
      funext x
      simp only [F, pow_succ]
      ring
    rw [hRewrite]
    exact (((continuous_id.pow m).mul Real.continuous_mul_log).div_const d).sub
      ((continuous_id.pow (m + 1)).mul continuous_const)
  have hDeriv : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt F (x ^ m * Real.log x) x := by
    intro x hx
    have hx0 : x ≠ 0 := hx.1.ne'
    have hpow : HasDerivAt (fun x : ℝ => x ^ (m + 1)) (d * x ^ m) x := by
      simpa [d] using hasDerivAt_pow (m + 1) x
    have hlog := (((Real.hasDerivAt_log hx0).div_const d).sub_const (1 / d ^ 2))
    refine (hpow.mul hlog).congr_deriv ?_
    simp only [pow_succ]
    field_simp [hx0, hd]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (zero_le_one' ℝ)
    hF.continuousOn hDeriv
    (IntervalIntegrable.continuousOn_mul intervalIntegral.intervalIntegrable_log'
      (continuous_id.pow m).continuousOn)]
  simp [F, d, neg_div]

private theorem legendreEval (n : ℕ) (x : ℝ) :
    Polynomial.aeval x (Polynomial.shiftedLegendre n) =
      ∑ i ∈ Finset.range (n + 1),
        (-1 : ℝ) ^ i * n.choose i * (n + i).choose n * x ^ i := by
  simp only [Polynomial.shiftedLegendre, map_sum, map_mul, Polynomial.aeval_C,
    Polynomial.aeval_X_pow]
  apply Finset.sum_congr rfl
  intro i _
  simp only [map_pow, map_neg, map_one, map_natCast]

private theorem oneSubPow (k : ℕ) (x : ℝ) :
    (1 - x) ^ k = ∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j * k.choose j * x ^ j := by
  rw [← neg_add_eq_sub, add_pow]
  apply Finset.sum_congr rfl
  intro j _
  rw [show -x = (-1 : ℝ) * x by ring, mul_pow]
  simp only [one_pow, mul_one]
  ring

theorem main : ∀ n k : ℕ, 2 ≤ n → 0 < k →
    (∫ x in (0 : ℝ)..1,
      Polynomial.aeval x (Polynomial.shiftedLegendre n) * x ^ n *
        (1 - x) ^ k * Real.log x) =
      ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (k + 1),
        (-1 : ℝ) ^ i * n.choose i * (n + i).choose n *
          ((-1 : ℝ) ^ j * k.choose j) *
          (-1 / ((n + i + j + 1 : ℕ) : ℝ) ^ 2) := by
  intro n k _ _
  let c : ℕ → ℕ → ℝ := fun i j =>
    (-1 : ℝ) ^ i * n.choose i * (n + i).choose n * ((-1 : ℝ) ^ j * k.choose j)
  let f : ℕ → ℕ → ℝ → ℝ := fun i j x => c i j * (x ^ (n + i + j) * Real.log x)
  have hExpand (x : ℝ) :
      Polynomial.aeval x (Polynomial.shiftedLegendre n) * x ^ n *
        (1 - x) ^ k * Real.log x =
      ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (k + 1), f i j x := by
    rw [legendreEval, oneSubPow]
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    simp only [f, c, pow_add]
    ring
  have hInt (i j : ℕ) : IntervalIntegrable (f i j) MeasureTheory.volume 0 1 :=
    IntervalIntegrable.const_mul
      (IntervalIntegrable.continuousOn_mul intervalIntegral.intervalIntegrable_log'
        (continuous_id.pow (n + i + j)).continuousOn) _
  simp_rw [hExpand]
  have hOuter (i : ℕ) :
      IntervalIntegrable (fun x => ∑ j ∈ Finset.range (k + 1), f i j x)
        MeasureTheory.volume 0 1 := by
    rw [show (fun x => ∑ j ∈ Finset.range (k + 1), f i j x) =
        ∑ j ∈ Finset.range (k + 1), f i j by
      funext x
      simp only [Finset.sum_apply]]
    exact IntervalIntegrable.sum (Finset.range (k + 1)) (fun j _ => hInt i j)
  rw [intervalIntegral.integral_finsetSum (fun i _ => hOuter i)]
  apply Finset.sum_congr rfl
  intro i _
  rw [intervalIntegral.integral_finsetSum (fun j _ => hInt i j)]
  apply Finset.sum_congr rfl
  intro j _
  rw [show (f i j) = (fun x => c i j * (x ^ (n + i + j) * Real.log x)) from rfl,
    intervalIntegral.integral_const_mul, logMoment]

end OMA.P_mo_331915

theorem OMA.solution : type_of% @OMA.S_mo_331915.main :=
  OMA.P_mo_331915.main
