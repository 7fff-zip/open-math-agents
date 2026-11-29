import OMAStatements.S_mo_117867
import Mathlib

open OMA.S_mo_117867

namespace Proof_mo_117867

theorem main : ∀ m : ℕ, ∃ Q R : Fin (m+2) → M,
    fits Q ∧ fits R ∧ Q 0 * R 1 ≠ R 1 * Q 0 := by
  intro m
  let A : M := !![-1,0;0,1]
  let B : M := !![0,-1;-1,0]
  let C : M := !![-1,0;0,-1]
  let H : M := !![1,1;1,-1]
  let Q (i : Fin (m+2)) := if i.val = 0 then A else C
  let R (i : Fin (m+2)) := if i.val = 1 then B else C
  have ortho (T : M) (h : T = A ∨ T = B ∨ T = C) : T.transpose*T = 1 := by
    rcases h with rfl|rfl|rfl <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      norm_num [A,B,C,Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply]
  have hc (n : ℕ) : C.mulVec (input n) = -(input n) := by
    ext j
    fin_cases j <;> simp [C,input,Matrix.mulVec, dotProduct,Fin.sum_univ_two]
  refine ⟨Q,R,⟨?_,1, by simp,?_⟩,⟨?_,H, by norm_num [H,Matrix.det_fin_two_of],?_⟩,?_⟩
  · intro i
    by_cases h : i.val = 0
    · simp only [Q,if_pos h,h]
      refine ⟨ortho _ (Or.inl rfl),?_⟩
      ext j
      fin_cases j <;> norm_num [A,input,Matrix.mulVec,dotProduct,Fin.sum_univ_two]
    · simpa only [Q,if_neg h] using And.intro (ortho _ (Or.inr (Or.inr rfl))) (hc i.val)
  · intro i
    refine ⟨![(-1:ℝ),if i.val = 0 then 1 else -1],?_⟩
    by_cases h : i.val = 0 <;> simp only [Q,h,if_true,if_false] <;> ext a b <;> fin_cases a <;> fin_cases b <;>
      norm_num [Q,h,A,C,Matrix.diagonal]
  · intro i
    by_cases h : i.val = 1
    · simp only [R,if_pos h,h]
      refine ⟨ortho _ (Or.inr (Or.inl rfl)),?_⟩
      ext j
      fin_cases j <;> norm_num [B,input,Matrix.mulVec,dotProduct,Fin.sum_univ_two]
    · simpa only [R,if_neg h] using And.intro (ortho _ (Or.inr (Or.inr rfl))) (hc i.val)
  · intro i
    refine ⟨![(-1:ℝ),if i.val = 1 then 1 else -1],?_⟩
    by_cases h : i.val = 1 <;> simp only [R,h,if_true,if_false] <;> ext a b <;> fin_cases a <;> fin_cases b <;>
      norm_num [R,h,B,C,H,Matrix.mul_apply,Matrix.diagonal,Fin.sum_univ_two]
  · intro eq
    have h := congrArg (fun T : M => T 0 1) eq
    norm_num [Q,R,A,B,Matrix.mul_apply,Fin.sum_univ_two,Fin.val_one] at h

end Proof_mo_117867

theorem OMA.solution : type_of% @OMA.S_mo_117867.main := Proof_mo_117867.main
