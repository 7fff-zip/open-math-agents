import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H2_R1_H2_R2

open scoped Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R1_H2_R1_H2_R2.H1 := by
  intro m₁ m₂ W hcard
  let W₁ := W.filter (fun v => (v.1 1 : ℝ) = v.2 1)
  let W₂ := W.filter (fun v => ¬ ((v.1 1 : ℝ) = v.2 1))
  have hcov : W ⊆ W₁ ∪ W₂ := by
    intro v hv
    by_cases heq : (v.1 1 : ℝ) = v.2 1
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hv, heq⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hv, heq⟩)
  have hsum : W.card ≤ W₁.card + W₂.card :=
    (Finset.card_le_card hcov).trans (Finset.card_union_le W₁ W₂)
  by_cases h₁ : m₁ ≤ W₁.card
  · obtain ⟨W', hW'sub, hW'card⟩ := Finset.exists_subset_card_eq h₁
    refine Or.inl ⟨W', hW'sub.trans (Finset.filter_subset _ W), hW'card, ?_⟩
    intro v hv
    exact (Finset.mem_filter.mp (hW'sub hv)).2
  · have h₂ : m₂ ≤ W₂.card := by omega
    obtain ⟨W', hW'sub, hW'card⟩ := Finset.exists_subset_card_eq h₂
    refine Or.inr ⟨W', hW'sub.trans (Finset.filter_subset _ W), hW'card, ?_⟩
    intro v hv
    exact (Finset.mem_filter.mp (hW'sub hv)).2
