import OMAStatements.S_mo_202981
import Mathlib

open OMA.S_mo_202981

theorem mo202981_ext_zero :
    extPow 2 (Matrix.of (fun _ _ => (1 : ℝ)) : Matrix (Fin 3) (Fin 3) ℝ) = 0 := by
  funext I J
  simp [extPow, Matrix.det_fin_two]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_202981.main) := by
  intro h
  have hp : IsPrimitive (Matrix.of (fun _ _ => (1 : ℝ)) : Matrix (Fin 3) (Fin 3) ℝ) :=
    ⟨1, fun i j => by simp⟩
  obtain ⟨k, hk⟩ := h 3 2 _ (by norm_num) (by norm_num) hp
  rw [mo202981_ext_zero] at hk
  let I : {s : Finset (Fin 3) // s.card = 2} := ⟨{0, 1}, by decide⟩
  let J : {s : Finset (Fin 3) // s.card = 2} := ⟨{0, 2}, by decide⟩
  have hIJ : I ≠ J := by
    intro e
    have := congrArg Subtype.val e
    simp [I, J] at this
    exact absurd this (by decide)
  have := hk I J
  rcases k with _ | k
  · simp [Matrix.one_apply_ne hIJ] at this
  · simp [zero_pow (Nat.succ_ne_zero k)] at this
