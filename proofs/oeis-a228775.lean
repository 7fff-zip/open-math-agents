import OMAStatements.S_oeis_a228775
import Mathlib

open OMA.S_oeis_a228775
private theorem a12 : a 12 = 43 := by
  unfold a
  have hleast : IsLeast {j : ℕ | 1 ≤ j ∧ ¬ ∃ p : ℕ, p.Prime ∧ j * 12 < p ∧ p ≤ (j + 1) * 12} 44 := by
    constructor
    · constructor
      · decide
      · intro ⟨p, hp, hlo, hhi⟩
        interval_cases p <;> norm_num at hp
    · intro j hj
      by_contra! hlt
      have h : ∀ j ∈ Finset.Icc 1 43, ∃ p ∈ Finset.Icc (j * 12 + 1) ((j + 1) * 12), p.Prime := by decide +kernel
      obtain ⟨p, hp, hprime⟩ := h j (Finset.mem_Icc.mpr ⟨hj.1, by omega⟩)
      exact hj.2 ⟨p, hprime, by have := (Finset.mem_Icc.mp hp).1; omega, (Finset.mem_Icc.mp hp).2⟩
  rw [hleast.csInf_eq]

private theorem logbound : Real.log 516 < (13 : ℝ) / 2 := by
  apply (Real.log_lt_iff_lt_exp (by norm_num)).mpr
  have h := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 13 / 2 by norm_num) 12
  norm_num [Finset.sum_range_succ] at h
  linarith

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a228775.main) := by
  intro h
  have hh := h 12 (by decide)
  rw [a12] at hh
  norm_num at hh
  have hn : 0 ≤ Real.log 516 := Real.log_nonneg (by norm_num)
  nlinarith [logbound]