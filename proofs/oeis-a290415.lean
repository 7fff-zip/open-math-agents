import OMAStatements.S_oeis_a290415
-- Credit: @LordMike. Shortened from the proof by @Louis454545.
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a290415.main) := fun ⟨_, h⟩ => absurd (h 8 (by norm_num)) (by decide +kernel)
