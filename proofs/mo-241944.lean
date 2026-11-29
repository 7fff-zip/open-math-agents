import OMAStatements.S_mo_241944

open OMA.S_mo_241944

theorem OMA.solution : type_of% @OMA.S_mo_241944.main := by
  intro V E _ _ _ tail head s t hst cap c hcap f hf
  have negCost (g : E → ℝ) : cost (-c) g = -cost c g := by
    simp [cost, Finset.sum_neg_distrib]
  simp only [negCost, neg_le_neg_iff, neg_neg, iff_self, and_self]
