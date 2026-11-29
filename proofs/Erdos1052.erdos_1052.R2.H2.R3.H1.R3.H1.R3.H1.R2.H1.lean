import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R3_H1_R2
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H2.R3.H1.R3.H1.R3.H1.R2.H1
-- Credit: @weed1231
-- The same finite-divisor argument is applied to the distinct primitive and imprimitive parents.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R3_H1_R2.H1 := by
  intro n S hn hpos
  have hsub : S.filter (fun p => p ∣ n) ⊆ Finset.Icc 1 n := by
    intro p hp
    obtain ⟨hpS, hdiv⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_Icc.mpr ⟨hpos p hpS, Nat.le_of_dvd hn hdiv⟩
  simpa using Finset.card_le_card hsub
