import OMAStatements.S_mo_420675
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_420675.main := by
  intro R S _ _ t q _
  letI : TopologicalSpace R := t.toTopologicalSpace
  refine ⟨RingTopology.coinduced q, RingTopology.coinduced_continuous q, ?_⟩
  intro v hv
  exact sInf_le (show TopologicalSpace.coinduced q t.toTopologicalSpace ≤
    v.toTopologicalSpace from continuous_iff_coinduced_le.mp hv)
