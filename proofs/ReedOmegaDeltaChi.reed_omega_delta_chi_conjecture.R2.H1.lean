import OMAReductions.R_ReedOmegaDeltaChi_reed_omega_delta_chi_conjecture_R2

-- Step ReedOmegaDeltaChi.reed_omega_delta_chi_conjecture.R2.H1: hypothesis H1 of reduction ReedOmegaDeltaChi.reed_omega_delta_chi_conjecture.R2
-- Credit: @dogaozden

/-- ω ≤ Δ + 1: a vertex of a finite clique is adjacent to all other clique vertices. -/
theorem OMA.ReedInf.omega_le {V : Type} (G : SimpleGraph V) : G.ecliqueNum ≤ G.emaxDegree + 1 := by
  classical
  unfold SimpleGraph.ecliqueNum
  refine iSup₂_le fun s hs => ?_
  rcases s.eq_empty_or_nonempty with he | ⟨v, hv⟩
  · simp [he]
  · have hsub : ((s.erase v : Finset V) : Set V) ⊆ G.neighborSet v := by
      intro w hw
      rw [Finset.mem_coe, Finset.mem_erase] at hw
      exact hs hv hw.2 (Ne.symm hw.1)
    have h1 : (((s.erase v).card : ℕ) : ℕ∞) ≤ G.edegree v := by
      unfold SimpleGraph.edegree
      rw [← Set.encard_coe_eq_coe_finsetCard]
      first
        | exact Set.encard_le_encard hsub
        | exact Set.encard_mono hsub
    have h2 : G.edegree v ≤ G.emaxDegree := le_iSup (fun v => G.edegree v) v
    have h3 : s.card = (s.erase v).card + 1 := (Finset.card_erase_add_one hv).symm
    rw [h3]
    push_cast
    have h4 := h1.trans h2
    gcongr

theorem OMA.solution : OMA.R_ReedOmegaDeltaChi_reed_omega_delta_chi_conjecture_R2.H1 := by
  intro V G h
  have hω := OMA.ReedInf.omega_le G
  calc 2 * G.chromaticNumber ≤ 2 * G.ecliqueNum := by gcongr
    _ = G.ecliqueNum + G.ecliqueNum := two_mul _
    _ ≤ G.ecliqueNum + (G.emaxDegree + 1) := by gcongr
    _ ≤ G.ecliqueNum + G.emaxDegree + 2 := by
        rw [← add_assoc]
        gcongr
        norm_num

