import OMAStatements.S_arxiv_2608_21648

theorem OMA.solution : type_of% @OMA.S_arxiv_2608_21648.main := by
  intro X _ _ _ f hf
  obtain ⟨K, hK, hlt, hdist⟩ := hf
  let c : NNReal := ⟨K, hK⟩
  have hc : ContractingWith c f := by
    refine ⟨?_, LipschitzWith.of_dist_le_mul ?_⟩
    · exact_mod_cast hlt
    · exact hdist
  exact ⟨hc.fixedPoint f, hc.fixedPoint_isFixedPt, fun _ hy => hc.fixedPoint_unique hy⟩