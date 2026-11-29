import OMAStatements.S_mo_357664
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open OMA.S_mo_357664

private theorem equal_cost (t : ℝ) (ht : 0 < t) :
    cost 4 1 (1 / 2) (1 / 2) t = t * Real.log (t / 2) + 5 / 2 - t := by
  have hlogs : Real.log (t / 4) + Real.log (t / 1) = 2 * Real.log (t / 2) := calc
    _ = Real.log ((t / 4) * (t / 1)) :=
      (Real.log_mul (div_ne_zero ht.ne' (by norm_num)) (div_ne_zero ht.ne' one_ne_zero)).symm
    _ = Real.log ((t / 2) ^ 2) := by ring_nf
    _ = _ := by norm_num [Real.log_pow]
  unfold cost kl
  linear_combination (t / 2) * hlogs

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_357664.main) := by
  intro h
  have hle := (h 4 1 (1 / 2) (1 / 2) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2
  have hG : geometric 4 1 (1 / 2) (1 / 2) = 2 := by
    have hroot : √(4 : ℝ) = 2 := (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)
    unfold geometric
    rw [show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, div_one, Real.one_rpow, mul_one,
      Real.rpow_div_two_eq_sqrt 1 (by norm_num), Real.rpow_one, hroot]
  have hH : harmonic 4 1 (1 / 2) (1 / 2) = 8 / 5 := by norm_num [harmonic]
  rw [hG, hH, equal_cost _ (by norm_num), equal_cost _ (by norm_num)] at hle
  have hlog := Real.self_sub_one_lt_mul_log (x := (4 / 5 : ℝ)) (by norm_num) (by norm_num)
  norm_num at hle hlog
  linarith
