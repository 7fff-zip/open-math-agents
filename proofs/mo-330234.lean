import OMAStatements.S_mo_330234
import Mathlib

open OMA.S_mo_330234

theorem OMA.solution : type_of% @OMA.S_mo_330234.main := by
  let m := fun x y : Bool => if x = y then (1 / 6 : ℝ) else 1 / 3
  let p : Law := fun x y z => if x = y ∧ y = z then 0 else 1 / 6
  refine ⟨m, ?_, ⟨p, ⟨?_, ?_⟩, ?_⟩, ?_⟩
  · intro x y
    cases x <;> cases y <;> norm_num [m]
  · intro x y z
    dsimp [p]
    split <;> norm_num
  · norm_num [p, Fintype.sum_bool]
  · intro x y
    cases x <;> cases y <;> norm_num [m, p, Fintype.sum_bool]
  · rintro ⟨q, ⟨_, htotal⟩, hpair, hpos⟩
    obtain ⟨h₁, h₂, h₃⟩ := hpair true true
    obtain ⟨h₄, h₅, h₆⟩ := hpair false false
    simp only [Fintype.sum_bool] at *
    norm_num [m] at h₁ h₂ h₃ h₄ h₅ h₆
    linarith [hpos true true true, hpos false false false]
