import OMAStatements.S_mo_387409
import Mathlib

open OMA.S_mo_387409

private theorem rawCoeff (M N m n s q : ℕ) :
    raw M N m n s q = PowerSeries.coeff s (series M N m q * (series M N m 0)^n) := by
  classical
  let g (j : Fin (n+1)) (i : Fin (m+1)) := (i.val : ℝ)^(if j = 0 then q else 0) * mass M N m i
  have h : (∏ j : Fin (n+1), ∑ i : Fin (m+1), PowerSeries.monomial i.val (g j i)) =
      series M N m q * (series M N m 0)^n := by
    rw [Fin.prod_univ_succ]
    simp [g, series]
  rw [← h, Finset.prod_univ_sum]
  simp only [Fintype.piFinset_univ, map_sum, PowerSeries.prod_monomial,
    PowerSeries.coeff_monomial]
  unfold raw
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : (∑ j, (x j).val) = s
  · simp only [if_pos hx, if_pos hx.symm]
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ (f := fun j => g j (x j))]
    simp [g, mul_assoc]
  · simp [hx, Ne.symm hx]

theorem OMA.solution : type_of% @OMA.S_mo_387409.main := by
  intro M N m n s _ _ _
  simp only [rawCoeff]

