import OMAStatements.S_mo_310155
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open OMA.S_mo_310155

private theorem determinant_products (x y : Fin 4 → ℚ) :
    (show Matrix (Fin 4) (Fin 4) ℚ from fun i => ![x i, y i, x i * y i, 1]).det =
      ((x 0 - x 2) * (x 1 - x 3)) * ((y 0 - y 1) * (y 2 - y 3)) -
      ((x 0 - x 1) * (x 2 - x 3)) * ((y 0 - y 2) * (y 1 - y 3)) := by
  have hrow : (Fin.succ : Fin 3 → Fin 4) = ![1, 2, 3] := by funext i; fin_cases i <;> rfl
  have h₀ : (0 : Fin 4).succAbove = ![1, 2, 3] := by funext i; fin_cases i <;> rfl
  have h₁ : (1 : Fin 4).succAbove = ![0, 2, 3] := by funext i; fin_cases i <;> rfl
  have h₂ : (2 : Fin 4).succAbove = ![0, 1, 3] := by funext i; fin_cases i <;> rfl
  have h₃ : (3 : Fin 4).succAbove = ![0, 1, 2] := by funext i; fin_cases i <;> rfl
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix, hrow, h₀, h₁, h₂, h₃]
  norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail,
    Function.comp_apply]
  ring

private theorem denom_ne_zero {n : ℕ} (hn : 0 < n) : (denom n : ℚ) ≠ 0 := by
  unfold denom
  push_cast
  exact sub_ne_zero.mpr (ne_of_gt (pow_lt_pow_left₀ (by norm_num) (by norm_num) hn.ne'))

private theorem a_sub_a {r s : ℕ} (hr : 0 < r) (hs : 0 < s) :
    a r - a s = (differenceNumerator r s : ℚ) / ((denom r : ℚ) * (denom s : ℚ)) := by
  unfold a differenceNumerator
  rw [div_sub_div _ _ (denom_ne_zero hr) (denom_ne_zero hs)]
  push_cast
  ring

theorem OMA.solution : type_of% @OMA.S_mo_310155.main := by
  intro j k hj hk
  change (show Matrix (Fin 4) (Fin 4) ℚ from fun i =>
    ![a (j i), a (k i), a (j i) * a (k i), 1]).det ≠ 0 ↔ _
  rw [determinant_products, sub_ne_zero]
  simp only [a_sub_a (hj _) (hj _), a_sub_a (hk _) (hk _), div_mul_div_comm]
  have hden :
      (((denom (j 0) : ℚ) * denom (j 2)) * ((denom (j 1) : ℚ) * denom (j 3))) *
        (((denom (k 0) : ℚ) * denom (k 1)) * ((denom (k 2) : ℚ) * denom (k 3))) =
      (((denom (j 0) : ℚ) * denom (j 1)) * ((denom (j 2) : ℚ) * denom (j 3))) *
        (((denom (k 0) : ℚ) * denom (k 2)) * ((denom (k 1) : ℚ) * denom (k 3))) := by ring
  rw [hden]
  have hj' (i : Fin 4) := denom_ne_zero (hj i)
  have hk' (i : Fin 4) := denom_ne_zero (hk i)
  have hn := mul_ne_zero
    (mul_ne_zero (mul_ne_zero (hj' 0) (hj' 1)) (mul_ne_zero (hj' 2) (hj' 3)))
    (mul_ne_zero (mul_ne_zero (hk' 0) (hk' 2)) (mul_ne_zero (hk' 1) (hk' 3)))
  rw [ne_eq, div_left_inj' hn]
  exact_mod_cast (Iff.rfl : _ ↔ _)
