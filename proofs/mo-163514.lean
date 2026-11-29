import OMAStatements.S_mo_163514
import Mathlib

open OMA.S_mo_163514

private theorem countWays (P : ℕ) (f : ℤ × ℕ → Bool) (n : ℕ) (y : ℤ) (k : ℕ) :
    (∑ signs : Fin n → Bool, if f (walk P n signs y k) then 1 else 0) = ways P f n y k := by
  induction n generalizing y k with
  | zero => cases h : f (y,k) <;> simp [walk, ways, h]
  | succ n ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (n+1) => Bool)).sum_comp]
    rw [Fintype.sum_prod_type]
    simp [Fin.consEquiv, walk, ways, ih, add_comm]

theorem OMA.solution : type_of% @OMA.S_mo_163514.main := by
  intro T P Q X _ _ 
  dsimp only
  intro _
  unfold countPaths
  rw [countWays P (fun a => decide (a = (X,Q))), countWays P (fun a : ℤ × ℕ => decide (a.1 = X))]
