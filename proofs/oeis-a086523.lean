import OMAStatements.S_oeis_a086523

-- Every term is 0 or 5 mod 12 (induction on seq: the next term p is odd with 2q = h + p for a prime q,
-- and h is 0 or 5 mod 12), so 11 is never a term.
open OMA.S_oeis_a086523 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a086523.main) := fun H => by
  have hd (l : List ℕ) : l.headD 0 = 0 ∨ l.headD 0 ∈ l := by cases l <;> simp
  have inv (k) : ∀ x ∈ seq k, x = 0 ∨ x % 12 = 5 := by
    induction k with
    | zero => simp [seq]
    | succ k ih =>
      refine List.forall_mem_cons.2 ⟨?_, ih⟩
      have := (hd (seq k)).imp_right (ih _)
      rcases Nat.eq_zero_or_pos (next (seq k)) with h | h
      · exact .inl h
      obtain ⟨hp, ⟨c, hc⟩, -, q, hq, e⟩ : next (seq k) ∈ _ := Nat.sInf_mem (Nat.nonempty_of_pos_sInf h)
      have := hp.eq_one_or_self_of_dvd 3; have := hq.eq_one_or_self_of_dvd 2; have := hq.eq_one_or_self_of_dvd 3
      have := hq.two_le; have := hp.two_le
      omega
  obtain ⟨n, -, h⟩ := H 11 (by norm_num) (by norm_num)
  have := (hd (seq (n-1))).imp_right (inv _ _)
  unfold a at h
  omega
