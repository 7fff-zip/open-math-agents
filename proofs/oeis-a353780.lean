import OMAStatements.S_oeis_a353780

open OMA.S_oeis_a353780

lemma alldigits (d : ℕ) (hd : d < 10) : d ∈ Nat.digits 10 1023456789 := by
  interval_cases d <;> decide
lemma next_zero (l : List ℕ) (hl : l.getLastD 0 = 1023456789) : next l = 0 := by
  classical
  have hne : l ≠ [] := by intro h; simp [h] at hl
  unfold next
  rw [if_neg hne]
  apply Nat.sInf_eq_zero.mpr
  right
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro m hm
  obtain ⟨hmpos, _, _, _, hd⟩ := hm
  obtain ⟨d, hdm⟩ := List.exists_mem_of_ne_nil (Nat.digits 10 m) (Nat.digits_ne_nil_iff_ne_zero.mpr (by omega))
  have hdlt : d < 10 := Nat.digits_lt_base (by decide) hdm
  have hdn := hd d hdm
  rw [hl] at hdn
  exact hdn (alldigits d hdlt)
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a353780.main) := by
  rintro ⟨hpos, _, hsur⟩
  obtain ⟨n, hn⟩ := hsur 1023456789 (by decide)
  have hl : (pre (n+1)).getLastD 0 = 1023456789 := by
    simpa [pre, a] using hn
  have hz : a (n+1) = 0 := next_zero _ hl
  have := hpos (n+1)
  omega