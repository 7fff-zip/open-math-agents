import OMAStatements.S_oeis_a306211
import Mathlib

open OMA.S_oeis_a306211

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a306211.main) := by
  intro h
  obtain ⟨n, hn⟩ := h.2 6 (by omega)
  have hh := h.1 n 6 hn
  omega