import OMAStatements.S_oeis_a214305
import Mathlib

open OMA.S_oeis_a214305

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a214305.main) := by
  intro h
  have hf : IsPoulet 5461 ∧ bigOmega 5461 = 2 ∧ gpf 5461 = 127 ∧ IsPoulet 55245 := by
    unfold IsPoulet bigOmega gpf
    decide +kernel
  obtain ⟨h1, h2, hg, h3⟩ := hf
  have hd : gpf 5461 ∣ 55245 := by rw [hg]; norm_num
  obtain ⟨n, hn, he⟩ := h.2.1 5461 55245 h1 h2 h3 (by omega) hd
  rw [hg] at he
  omega