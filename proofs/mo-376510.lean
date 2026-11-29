import OMAStatements.S_mo_376510
import Mathlib

-- Problem mo-376510: for no positive integer n is the set of ratios |{x : x ^ n = 1}| / |G| over
-- finite groups G equal to the rationals in [0, 1].
-- The identity always satisfies x ^ n = 1, so every ratio is positive and 0 is never attained.

namespace OMA.P_mo_376510

open OMA.S_mo_376510

theorem zero_not_mem (n : ℕ) : (0 : ℚ) ∉ J n := by
  rintro ⟨G, _, _, h⟩
  have hX : 0 < Nat.card {x : G // x ^ n = 1} := by
    have : Nonempty {x : G // x ^ n = 1} := ⟨⟨1, one_pow n⟩⟩
    exact Nat.card_pos
  have hG : 0 < Nat.card G := Nat.card_pos
  have hpos : (0 : ℚ) < (Nat.card {x : G // x ^ n = 1} : ℚ) / (Nat.card G : ℚ) := by
    apply div_pos <;> exact_mod_cast ‹_›
  linarith

end OMA.P_mo_376510

theorem OMA.solution : type_of% @OMA.S_mo_376510.main := by
  intro n _ h
  apply OMA.P_mo_376510.zero_not_mem n
  rw [h]
  exact ⟨le_refl 0, zero_le_one⟩
