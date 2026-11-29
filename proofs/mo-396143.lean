import OMAStatements.S_mo_396143
import Mathlib

open OMA.S_mo_396143

private theorem count_paths (sym : Bool) (n a b k l : ℕ) (s : ℕ × ℕ) :
    (words k).countP (fun w => valid sym a b s w && l + w.count true == n) =
      paths sym n a b k l s := by
  induction k generalizing l s with
  | zero => simp [words,valid,paths,List.scanl]
  | succ k ih =>
    cases h : inside a b s
    · simp [words,paths,h,valid,List.scanl,Function.comp_def]
    · have plus (z : ℕ) : l+1+z = l+(z+1) := by omega
      simpa [words,paths,h,valid,Function.comp_def,plus] using
        congrArg₂ (· + ·) (ih (l+1) (step sym s true)) (ih l (step sym s false))

theorem OMA.solution : type_of% @OMA.S_mo_396143.main := by
  intro sym n a b
  simpa using count_paths sym n a b (2*n) 0 (0,0)
