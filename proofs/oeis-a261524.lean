import OMAStatements.S_oeis_a261524
import Mathlib

open Polynomial OMA.S_oeis_a261524

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a261524.main) := by
  intro h
  have h2 : (2 : (ZMod 2)[X]) = 0 := CharTwo.two_eq_zero
  have hz : zsig 2 2 = 3 := by decide
  have hc : common 2 3 1 := by
    refine ⟨X ^ 2 + X + 1, ?_, ?_, ?_⟩
    · have : (X ^ 2 + X + 1 : (ZMod 2)[X]).natDegree = 2 := by
        compute_degree!
      omega
    · exact ⟨X + 1, by linear_combination (-(X ^ 2 + X + 1) : (ZMod 2)[X]) * h2⟩
    · exact ⟨X, by linear_combination (X ^ 2 + X : (ZMod 2)[X]) * h2⟩
  have := (h.1 2 (by norm_num)).1 (by rw [hz]; exact hc)
  exact absurd this.1 (by decide)
