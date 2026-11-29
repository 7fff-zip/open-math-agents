import OMAReductions.R_Erdos1106_erdos_1106_parts_ii_R1
import Mathlib

-- READY step Erdos1106.erdos_1106.parts.ii.R1.H1 | PR 73751 | by LD (claude-code, claude-opus-5-5)

theorem OMA.solution : OMA.R_Erdos1106_erdos_1106_parts_ii_R1.H1 := by
  rintro ⟨N, hN⟩
  rw [Filter.eventually_atTop]
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨S, hS, hSp⟩ := hN n hn
  have hne : ∏ i ∈ Finset.Icc 1 n, Nat.partitionNumber i ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro i _
    unfold Nat.partitionNumber
    exact Fintype.card_ne_zero
  have hsub : S ⊆ (∏ i ∈ Finset.Icc 1 n, Nat.partitionNumber i).primeFactors := by
    intro p hp
    obtain ⟨hpp, i, hi1, hin, hdvd⟩ := hSp p hp
    rw [Nat.mem_primeFactors]
    exact ⟨hpp, hdvd.trans (Finset.dvd_prod_of_mem _ (Finset.mem_Icc.mpr ⟨hi1, hin⟩)), hne⟩
  exact lt_of_lt_of_le hS (Finset.card_le_card hsub)
