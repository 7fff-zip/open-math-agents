import OMAReductions.R_Erdos1052_erdos_1052_R5_H2_R4

/-- If one odd prime power absorbs almost all the valuation of `2 * n`,
the number of remaining prime factors is bounded by the deficit. -/
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R5_H2_R4.H1 := by
  classical
  intro C
  let F : Set ℕ := ⋃ k ∈ Set.Iic (C + 3),
    {n | Erdos1052.IsUnitaryPerfect n ∧ n.primeFactors.card = k}
  have hF : F.Finite := (Set.finite_Iic (C + 3)).biUnion
    (fun k _ => OMA.R_Erdos1052_erdos_1052_R5.finite_card_primeFactors k)
  refine ⟨hF.toFinset.sup (padicValNat 2), ?_⟩
  intro n hn hA q hq hdeficit
  have budget := OMA.R_Erdos1052_erdos_1052_R5_H2_R4.two_adic_budget hn hq
  have hcardQ := Finset.card_erase_of_mem hq
  have hcardTwo : n.primeFactors.card ≤ (n.primeFactors.erase 2).card + 1 := by
    by_cases h2 : 2 ∈ n.primeFactors
    · rw [Finset.card_erase_of_mem h2]
      omega
    · simp [Finset.erase_eq_of_notMem h2]
  have hcard : n.primeFactors.card ≤ C + 3 := by omega
  have hnF : n ∈ F := by
    simp only [F, Set.mem_iUnion, Set.mem_Iic, Set.mem_ofPred_eq]
    exact ⟨n.primeFactors.card, hcard, hn, rfl⟩
  have hsup : padicValNat 2 n ≤ hF.toFinset.sup (padicValNat 2) :=
    Finset.le_sup (f := padicValNat 2) (Set.Finite.mem_toFinset hF |>.mpr hnF)
  exact (not_lt_of_ge hsup) hA
