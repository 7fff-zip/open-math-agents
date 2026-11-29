import OMAReductions.R_ReedOmegaDeltaChi_reed_omega_delta_chi_conjecture_for_finite_graphs_R2

-- Step ReedOmegaDeltaChi.reed_omega_delta_chi_conjecture_for_finite_graphs.R2.H1: hypothesis H1 of reduction ReedOmegaDeltaChi.reed_omega_delta_chi_conjecture_for_finite_graphs.R2
-- Credit: @dogaozden

/-- ω ≤ Δ + 1: a vertex of a maximum clique is adjacent to the other clique vertices. -/
theorem OMA.Reed.cliqueNum_le {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : G.cliqueNum ≤ G.maxDegree + 1 := by
  obtain ⟨s, hs⟩ := G.exists_isNClique_cliqueNum
  rcases s.eq_empty_or_nonempty with he | ⟨v, hv⟩
  · have h := hs.card_eq
    rw [he, Finset.card_empty] at h
    omega
  · have hsub : s.erase v ⊆ G.neighborFinset v := by
      intro w hw
      rw [Finset.mem_erase] at hw
      rw [SimpleGraph.mem_neighborFinset]
      exact hs.isClique hv hw.2 (Ne.symm hw.1)
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hv, hs.card_eq, SimpleGraph.card_neighborFinset_eq_degree] at h1
    have h2 := G.degree_le_maxDegree v
    omega

theorem OMA.solution : OMA.R_ReedOmegaDeltaChi_reed_omega_delta_chi_conjecture_for_finite_graphs_R2.H1 := by
  intro V _ _ G _ h
  have hω := OMA.Reed.cliqueNum_le G
  have hfin : G.chromaticNumber ≠ ⊤ := ne_top_of_le_ne_top (ENat.coe_ne_top _) h
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hfin
  rw [← hk] at h ⊢
  have hk' : k ≤ G.cliqueNum := by exact_mod_cast h
  have : 2 * k ≤ G.cliqueNum + G.maxDegree + 2 := by omega
  exact_mod_cast this
