import OMAStatements.S_oeis_a266612
-- Credit: @LordMike. Shortened from the proof by @VashaTS.
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a266612.main) := fun H => by
  exact absurd (H.2.1 4 (by norm_num)) (by decide +kernel)
