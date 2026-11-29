import OMAStatements.S_oeis_a203399
import Mathlib

/-!
# Refuting the vanishing part of the A203399 conjecture

For n = 18 the word (BBWBWW)^3 has period 6 and no reflection symmetry, so its dihedral orbit has
12 elements, although 12 does not divide 18. Hence T(18, 12) is not 0.
-/

namespace OMA.P_oeis_a203399

open OMA.S_oeis_a203399

/-- The word (BBWBWW)^3 of length 18. -/
def w0 : Fin 18 → Bool := fun x => [true, true, false, true, false, false].getD (x.val % 6) false

theorem orbit_w0 : (orbit w0).card = 12 := by decide +kernel

end OMA.P_oeis_a203399

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a203399.main) := by
  intro h
  have h0 := (h 18 12 (by norm_num) (by norm_num)).2 (by norm_num)
  have hpos : 0 < OMA.S_oeis_a203399.T 18 12 := by
    unfold OMA.S_oeis_a203399.T
    exact Finset.card_pos.2 ⟨_, Finset.mem_filter.2
      ⟨Finset.mem_image_of_mem _ (Finset.mem_univ OMA.P_oeis_a203399.w0),
        OMA.P_oeis_a203399.orbit_w0⟩⟩
  omega
