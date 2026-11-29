import OMAStatements.S_oeis_a329126

-- a 2 = 2 (2 qualifies, and any qualifying m is even, by b = 10), but 2 has no digit 1.
open OMA.S_oeis_a329126 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a329126.main) := fun h => by
  have : a 2 = 2 := le_antisymm (Nat.sInf_le ⟨by decide, fun b _ => by norm_num⟩)
    (le_csInf ⟨2, by decide, fun b _ => by norm_num⟩ fun m ⟨hm, h⟩ => Nat.le_of_dvd hm (by simpa [Nat.ofDigits_digits] using h 10 (by decide)))
  simpa [this] using h 2 (by decide)
