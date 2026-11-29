import OMAStatements.S_oeis_a214449

-- n = 188: a 188 = 159 (158^158 < 188! <= 159^159, m^m monotone), but 159 is not a minimiser for
-- 189! since |158^158 - 189!| < |159^159 - 189!| (norm_num), so b 189 = 159 is impossible.
open OMA.S_oeis_a214449 Nat in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a214449.main) := fun H => by
  have e : 188 ! ≤ 159 ^ 159 := by norm_num
  have h := (H 188 (by omega)).symm.trans (le_antisymm (Nat.sInf_le ⟨by omega, e⟩) (le_csInf ⟨_, by omega, e⟩ fun m ⟨_, hm⟩ => not_le.1 fun l => absurd (hm.trans (pow_le_pow l (by omega) l)) (by norm_num)))
  unfold b at h
  obtain ⟨-, h⟩ := h ▸ Nat.sInf_mem (nonempty_of_pos_sInf ((succ_pos 158).trans_le h.ge))
  have := h 158 (by omega)
  norm_num at this
