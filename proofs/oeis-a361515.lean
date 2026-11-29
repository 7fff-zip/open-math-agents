import OMAStatements.S_oeis_a361515

-- b n = 2 would make 2 the first index with a 2 = n, but a 1 = a 2 = 1, so index 1 comes first.
open OMA.S_oeis_a361515 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a361515.main) := fun h => by
  obtain ⟨n, -, hn⟩ := h.2.1 2 (by decide)
  unfold b at hn
  split_ifs at hn with hex
  have hs : sInf {k | 1 ≤ k ∧ a k = n} = 2 := by exact_mod_cast hn
  have hm := hs ▸ Nat.sInf_mem hex
  have := Nat.sInf_le (show 1 ∈ {k | 1 ≤ k ∧ a k = n} from ⟨le_rfl, (by decide +kernel : a 1 = a 2).trans hm.2⟩)
  omega
