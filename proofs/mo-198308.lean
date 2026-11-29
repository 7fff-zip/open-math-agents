import OMAStatements.S_mo_198308
import Mathlib

open OMA.S_mo_198308

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_198308.main := by
  intro n
  let A : Matrix (Fin (n+2)) (Fin (n+2)) ℝ :=
    fun i j => if i < j then 0 else if i.val ≤ j.val+1 then 1 else -1
  refine ⟨A, fun i j h => if_pos h, ?_, ?_, ?_, ?_⟩
  · intro i; simp [A]
  · intro i j h; simp [A, show ¬i<j by omega, show i.val ≤ j.val+1 by omega]
  · intro i j h; simp [A, show ¬i<j by omega, show ¬i.val ≤ j.val+1 by omega]
  · let t : Fin (n+2) := Fin.last (n+1)
    refine ⟨Pi.single t 1, Pi.single t 1, Pi.single t (1/2), ?_, ?_, ?_, t, ?_⟩
    · intro i; by_cases h : i=t <;> simp [Pi.single_apply,h,eq_comm]
    · rw [Matrix.mulVec_single_one]
      ext i
      change A i t = _
      by_cases h : i=t
      · subst i; simp [A]
      · have lt : i < t := lt_of_le_of_ne (Fin.le_last _) h
        simp [Matrix.col,A,lt,Pi.single_apply,h,Ne.symm h]
    · rw [Matrix.mulVec_single]
      ext i
      change (replacement A i t)*(1/2) = _
      by_cases h : i=t
      · subst i; norm_num [replacement,A]
      · have lt : i < t := lt_of_le_of_ne (Fin.le_last _) h
        have hn : i.val ≠ t.val+1 := by omega
        simp [replacement,A,h,hn,lt,Pi.single_apply,Ne.symm h]
    · norm_num
