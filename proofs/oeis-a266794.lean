import OMAStatements.S_oeis_a266794
-- Credit: @LordMike. Shortened from the proof by @rexmhall09.
import Mathlib

open OMA.S_oeis_a266794 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a266794.main) := fun ⟨h, g, _⟩ => by
  have := h 8 (by norm_num)
  have := h 6 (by norm_num)
  have := g 8 (by norm_num)
  have : a 4 = 5 := by decide +kernel
  norm_num at *
  omega
